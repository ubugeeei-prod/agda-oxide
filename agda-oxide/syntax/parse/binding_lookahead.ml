(* Decide from the tokens ahead whether a group binds names to a type. Nothing
   is consumed. A scan returns the position after what it recognized, or the
   position it was given when there is nothing to recognize. *)

let raw_kind = Cursor.raw_kind

(* The end of the group whose opening parenthesis is at [position]. *)
let parentheses_end cursor position =
  let rec scan current ~depth =
    if depth = 0 then current
    else
      match raw_kind cursor current with
      | Lex.End -> position
      | Lex.Left_paren -> scan (current + 1) ~depth:(depth + 1)
      | Lex.Right_paren -> scan (current + 1) ~depth:(depth - 1)
      | _ -> scan (current + 1) ~depth
  in
  scan (position + 1) ~depth:1

(* Names and patterns, as in [x _ (a , b) p@(c , d)]. *)
let rec names_end cursor position =
  let rec skip_names position =
    match raw_kind cursor position with
    | Lex.Name | Lex.Underscore -> skip_names (position + 1)
    | _ -> position
  in
  let ending = skip_names position in
  let after_pattern opening =
    let after = parentheses_end cursor opening in
    if after = opening then ending else names_end cursor after
  in
  match raw_kind cursor ending with
  | Lex.Left_paren -> after_pattern ending
  | Lex.At
    when ending > position
         && raw_kind cursor (ending - 1) = Lex.Name
         && raw_kind cursor (ending + 1) = Lex.Left_paren ->
      after_pattern (ending + 1)
  | _ -> ending

let is_double_brace cursor position =
  raw_kind cursor position = Lex.Left_brace
  && raw_kind cursor (position + 1) = Lex.Left_brace
  && Cursor.adjacent cursor position

(* [{x y}], [{{x}}], or [⦃ x ⦄] from its opening brace. *)
let hidden_names_end cursor position =
  let is_double = is_double_brace cursor position in
  let is_instance = is_double || raw_kind cursor position = Lex.Left_instance in
  let first = if is_double then position + 2 else position + 1 in
  let last = names_end cursor first in
  if last = first then position
  else
    match raw_kind cursor last with
    | Lex.Right_brace when not is_instance -> last + 1
    | Lex.Right_brace
      when raw_kind cursor (last + 1) = Lex.Right_brace
           && Cursor.adjacent cursor last ->
        last + 2
    | Lex.Right_instance when is_instance -> last + 1
    | _ -> position

(* Names with hidden ones between them, as in [x {y z} {{w}} v]. *)
let rec mixed_names_end cursor position =
  let ending = names_end cursor position in
  match raw_kind cursor ending with
  | Lex.Left_brace | Lex.Left_instance ->
      let after = hidden_names_end cursor ending in
      if after = ending then ending else mixed_names_end cursor after
  | _ -> ending

(* [@0], [@irr], and [@(tactic t)]. *)
let rec attributes_end cursor position =
  if raw_kind cursor position <> Lex.At then position
  else if raw_kind cursor (position + 1) <> Lex.Left_paren then
    attributes_end cursor (position + 2)
  else
    let after = parentheses_end cursor (position + 1) in
    if after = position + 1 then position else attributes_end cursor after

(* [x y : A] after the opening delimiter of its group. *)
let types_names cursor position =
  let first = attributes_end cursor position in
  let ending = mixed_names_end cursor first in
  ending > first && raw_kind cursor ending = Lex.Colon

(* [x y : A] or [x = y : A] after opening braces. *)
let types_hidden_names cursor position =
  let first = attributes_end cursor position in
  let first =
    if
      raw_kind cursor first = Lex.Name
      && raw_kind cursor (first + 1) = Lex.Equals
    then first + 2
    else first
  in
  let ending = names_end cursor first in
  ending > first && raw_kind cursor ending = Lex.Colon

(* [(x {y} : A)], [{x : A}], and [{{x : A}}] only begin a telescope. *)
let at_typed_binding (cursor : Cursor.cursor) =
  let opens_typed_group position =
    match raw_kind cursor position with
    | Lex.Left_paren -> types_names cursor (position + 1)
    | Lex.Left_brace when is_double_brace cursor position ->
        types_hidden_names cursor (position + 2)
    | Lex.Left_brace | Lex.Left_instance ->
        types_hidden_names cursor (position + 1)
    | _ -> false
  in
  let position = cursor.position in
  match Cursor.kind cursor with
  | Lex.Dot ->
      Cursor.adjacent cursor position && opens_typed_group (position + 1)
  | Lex.Left_paren | Lex.Left_brace | Lex.Left_instance ->
      opens_typed_group position
  | _ -> false

(* [(x)]: a name alone in parentheses. Upstream Agda reads [(x y)] as a
   pattern, not as two binders. *)
let parenthesized_name (cursor : Cursor.cursor) =
  (match raw_kind cursor (cursor.position + 1) with
  | Lex.Name | Lex.Underscore -> true
  | _ -> false)
  && raw_kind cursor (cursor.position + 2) = Lex.Right_paren

(* [p@(a , b)]: a name for the argument that a pattern takes apart. *)
let at_named_pattern (cursor : Cursor.cursor) =
  Cursor.kind cursor = Lex.Name
  && raw_kind cursor (cursor.position + 1) = Lex.At
  && raw_kind cursor (cursor.position + 2) = Lex.Left_paren

(* [A = X]: the name of a hidden argument and the binder for it. *)
let at_named_argument (cursor : Cursor.cursor) =
  Cursor.kind cursor = Lex.Name
  && raw_kind cursor (cursor.position + 1) = Lex.Equals
