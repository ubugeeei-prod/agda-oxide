let reflection_keyword cursor =
  Cursor.word cursor "quote"
  || Cursor.word cursor "quoteTerm"
  || Cursor.word cursor "unquote"

(* [⦇] and [⦈] standing alone are idiom brackets, never names. *)
let closes_idiom cursor =
  Cursor.kind cursor = Lex.Name && Cursor.matches cursor cursor.position "⦈"

let closes_ascii_idiom cursor =
  Cursor.kind cursor = Lex.Bar
  && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Right_paren
  && Cursor.adjacent cursor cursor.position

let starts_ascii_idiom (cursor : Cursor.cursor) =
  let bar = cursor.position + 1 in
  Cursor.raw_kind cursor bar = Lex.Bar
  && Cursor.adjacent cursor cursor.position
  &&
  match Lex.kind cursor.tokens (Cursor.token_at cursor bar + 1) with
  | Lex.Right_paren | Lex.Whitespace | Lex.Newline -> true
  | _ -> false

let starts_atom cursor =
  match Cursor.kind cursor with
  | Lex.Name -> not (Cursor.matches cursor cursor.position "⦈")
  | Lex.Underscore | Lex.Hole | Lex.Decimal | Lex.Natural | Lex.Negative
  | Lex.Exponent | Lex.String | Lex.Character | Lex.Left_paren | Lex.Left_brace
  | Lex.Left_instance | Lex.Dot | Lex.Markup_open ->
      true
  | Lex.Keyword -> Cursor.word cursor "record" || reflection_keyword cursor
  | _ -> false

let starts_tail cursor =
  match Cursor.kind cursor with
  | Lex.Lambda | Lex.Forall -> true
  | Lex.Keyword -> Cursor.word cursor "let" || Cursor.word cursor "do"
  | _ -> false

let starts_parenthesized (cursor : Cursor.cursor) spelling =
  let keyword = cursor.position + 1 in
  Cursor.kind cursor = Lex.Left_paren
  && Cursor.raw_kind cursor keyword = Lex.Keyword
  && Cursor.matches cursor keyword spelling

let binder_name cursor =
  match Cursor.kind cursor with
  | Lex.Name | Lex.Underscore -> Cursor.take cursor
  | _ -> Cursor.fail cursor "expected a binder name"

(* Binders and arrow domains also accept Agda's explicit unrestricted
   quantity. Declarations keep their own attribute grammar. *)
let erased ?(binder = false) ?(unrestricted = binder) cursor : Concrete.erasure
    =
  let at = Cursor.take cursor in
  let quantity =
    if Cursor.word cursor "0" || Cursor.word cursor "erased" then Concrete.Zero
    else if
      unrestricted && (Cursor.word cursor "ω" || Cursor.word cursor "plenty")
    then Concrete.Omega
    else if binder then
      Cursor.fail_at at
        "unsupported syntax: expected @0 or @erased for an erased binder, @ω \
         or @plenty for an unrestricted binder"
    else Cursor.fail_at at "unsupported syntax: expected @0 or @erased"
  in
  let annotation = Cursor.take cursor in
  if quantity = Zero && cursor.first_erasure = None then
    cursor.first_erasure <- Some at;
  { at; annotation; quantity }

let optional_erasure cursor =
  if Cursor.kind cursor = Lex.At then Some (erased cursor) else None

(* [@irr] and [@irrelevant] have the meaning of a dotted binder, and
   [@relevant] spells the default. Keep the actual @ tokens separately for
   the warning pass. *)
let irrelevance_attribute (cursor : Cursor.cursor) name =
  Cursor.matches cursor name "irr" || Cursor.matches cursor name "irrelevant"

let relevance_attribute (cursor : Cursor.cursor) =
  let name = cursor.position + 1 in
  Cursor.visible cursor name
  && (irrelevance_attribute cursor name || Cursor.matches cursor name "relevant")

(* Agda rejects a second relevance annotation on the same domain, a dot
   included. The result is whether the annotation marks irrelevance. *)
let take_relevance cursor ~seen =
  let irrelevant = irrelevance_attribute cursor (cursor.position + 1) in
  let at = Cursor.take cursor in
  if seen then Cursor.fail_at at "conflicting relevance annotations";
  ignore (Cursor.take cursor);
  Cursor.spend cursor;
  cursor.relevance_attributes <- at :: cursor.relevance_attributes;
  irrelevant

let arrow_attributes cursor =
  let rec read ~seen irrelevant quantity =
    if Cursor.kind cursor <> Lex.At then (irrelevant, quantity)
    else if relevance_attribute cursor then
      let marked = take_relevance cursor ~seen in
      read ~seen:true (irrelevant || marked) quantity
    else if Option.is_some quantity then
      Cursor.fail cursor "conflicting erasure annotations"
    else read ~seen irrelevant (Some (erased ~unrestricted:true cursor))
  in
  read ~seen:false false None

let hidden_open (cursor : Cursor.cursor) =
  let position = cursor.position in
  let opening = Cursor.kind cursor in
  ignore (Cursor.take cursor);
  if
    opening = Lex.Left_instance
    || (Cursor.adjacent cursor position && Cursor.accept cursor Lex.Left_brace)
  then Concrete.Instance
  else Concrete.Implicit

let closes_group cursor visibility =
  match (visibility, Cursor.kind cursor) with
  | Concrete.Explicit, Lex.Right_paren
  | Concrete.Implicit, Lex.Right_brace
  | Concrete.Instance, (Lex.Right_instance | Lex.Right_brace) ->
      true
  | _ -> false

let close_group cursor = function
  | Concrete.Explicit -> Cursor.expect cursor Lex.Right_paren
  | Concrete.Implicit -> Cursor.expect cursor Lex.Right_brace
  | Concrete.Instance ->
      if not (Cursor.accept cursor Lex.Right_instance) then (
        Cursor.expect cursor Lex.Right_brace;
        if not (Cursor.adjacent cursor (cursor.position - 1)) then
          Cursor.fail cursor "expected adjacent closing instance braces";
        Cursor.expect cursor Lex.Right_brace)

(* [(x)]: a name alone in parentheses. Upstream Agda reads [(x y)] as a
   pattern, not as two binders. *)
let parenthesized_name cursor =
  (match Cursor.raw_kind cursor (cursor.position + 1) with
  | Lex.Name | Lex.Underscore -> true
  | _ -> false)
  && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Right_paren

(* [(x {y} : A)], [{x : A}], and [{{x : A}}] only begin a telescope. *)
let at_typed_binding cursor =
  let pattern_end position =
    let depth = ref 1 in
    let current = ref (position + 1) in
    while !depth > 0 && Cursor.raw_kind cursor !current <> Lex.End do
      (match Cursor.raw_kind cursor !current with
      | Lex.Left_paren -> incr depth
      | Lex.Right_paren -> decr depth
      | _ -> ());
      incr current
    done;
    if !depth = 0 then !current else position
  in
  let rec names_end position =
    let current = ref position in
    while
      match Cursor.raw_kind cursor !current with
      | Lex.Name | Lex.Underscore -> true
      | _ -> false
    do
      incr current
    done;
    match Cursor.raw_kind cursor !current with
    | Lex.Left_paren ->
        let after = pattern_end !current in
        if after = !current then !current else names_end after
    | Lex.At
      when !current > position
           && Cursor.raw_kind cursor (!current - 1) = Lex.Name
           && Cursor.raw_kind cursor (!current + 1) = Lex.Left_paren ->
        let after = pattern_end (!current + 1) in
        if after = !current + 1 then !current else names_end after
    | _ -> !current
  in
  let rec groups_end ~mixed position =
    let ending = names_end position in
    if not mixed then ending
    else
      match Cursor.raw_kind cursor ending with
      | Lex.Left_brace | Lex.Left_instance ->
          let unicode = Cursor.raw_kind cursor ending = Lex.Left_instance in
          let opening = ending + 1 in
          let double =
            (not unicode)
            && Cursor.raw_kind cursor opening = Lex.Left_brace
            && Cursor.adjacent cursor ending
          in
          let first = if double then opening + 1 else opening in
          let last = names_end first in
          if last = first then ending
          else if
            (double || unicode)
            && Cursor.raw_kind cursor last = Lex.Right_instance
          then groups_end ~mixed (last + 1)
          else if Cursor.raw_kind cursor last <> Lex.Right_brace then ending
          else if double || unicode then
            if
              Cursor.raw_kind cursor (last + 1) = Lex.Right_brace
              && Cursor.adjacent cursor last
            then groups_end ~mixed (last + 2)
            else ending
          else groups_end ~mixed (last + 1)
      | _ -> ending
  in
  let rec attributes_end position =
    if Cursor.raw_kind cursor position <> Lex.At then position
    else if Cursor.raw_kind cursor (position + 1) = Lex.Left_paren then
      let after = pattern_end (position + 1) in
      if after = position + 1 then position else attributes_end after
    else attributes_end (position + 2)
  in
  let scan ~mixed position =
    let position = attributes_end position in
    let position =
      if
        (not mixed)
        && Cursor.raw_kind cursor position = Lex.Name
        && Cursor.raw_kind cursor (position + 1) = Lex.Equals
      then position + 2
      else position
    in
    let ending = groups_end ~mixed position in
    ending > position && Cursor.raw_kind cursor ending = Lex.Colon
  in
  let after position =
    match Cursor.raw_kind cursor position with
    | Lex.Left_paren -> scan ~mixed:true (position + 1)
    | Lex.Left_brace ->
        if
          Cursor.raw_kind cursor (position + 1) = Lex.Left_brace
          && Cursor.adjacent cursor position
        then scan ~mixed:false (position + 2)
        else scan ~mixed:false (position + 1)
    | Lex.Left_instance -> scan ~mixed:false (position + 1)
    | _ -> false
  in
  match Cursor.kind cursor with
  | Lex.Dot ->
      Cursor.adjacent cursor cursor.position && after (cursor.position + 1)
  | Lex.Left_paren | Lex.Left_brace | Lex.Left_instance -> after cursor.position
  | _ -> false

let qualified_name cursor =
  let first = Cursor.take cursor in
  while
    Cursor.joining_dot cursor
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Name
  do
    cursor.position <- cursor.position + 2
  done;
  (* [R.constructor]: a record's constructor by the keyword, last. *)
  if
    Cursor.joining_dot cursor
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Keyword
    && Cursor.matches cursor (cursor.position + 1) "constructor"
  then cursor.position <- cursor.position + 2;
  Cursor.node cursor first Concrete.Ident
