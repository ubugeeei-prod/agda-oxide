type telescope_part =
  | Parameters of int * Concrete.binding list
  | Local_declarations of int * Concrete.declaration list

type parenthesized_declaration =
  | No_declaration
  | Telescope_declaration of int * Concrete.declaration list
  | Let_atom of Concrete.expr

let reflection_keyword cursor =
  Cursor.word cursor "quote"
  || Cursor.word cursor "quoteTerm"
  || Cursor.word cursor "unquote"

(* [⦇] and [⦈] standing alone are idiom brackets, never names. *)
let closes_idiom cursor =
  Cursor.kind cursor = Lex.Name && Cursor.word cursor "⦈"

let closes_ascii_idiom cursor =
  Cursor.kind cursor = Lex.Bar
  && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Right_paren
  && Cursor.adjacent cursor cursor.position

let starts_ascii_idiom cursor =
  let bar = cursor.Cursor.position + 1 in
  Cursor.raw_kind cursor bar = Lex.Bar
  && Cursor.adjacent cursor cursor.position
  &&
  match Lex.kind cursor.tokens (Cursor.token_at cursor bar + 1) with
  | Lex.Right_paren | Lex.Whitespace | Lex.Newline -> true
  | _ -> false

let starts_atom cursor =
  match Cursor.kind cursor with
  | Lex.Name -> not (closes_idiom cursor)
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

let starts_parenthesized cursor spelling =
  let keyword = cursor.Cursor.position + 1 in
  Cursor.kind cursor = Lex.Left_paren
  && Cursor.raw_kind cursor keyword = Lex.Keyword
  && Cursor.matches cursor keyword spelling

let binder_name cursor =
  match Cursor.kind cursor with
  | Lex.Name | Lex.Underscore -> Cursor.take cursor
  | _ -> Cursor.fail cursor "expected a binder name"

let erased cursor =
  let at = Cursor.take cursor in
  if not (Cursor.word cursor "0" || Cursor.word cursor "erased") then
    Cursor.fail_at at "unsupported syntax: expected @0 or @erased";
  let annotation = Cursor.take cursor in
  if cursor.Cursor.first_erasure = None then cursor.first_erasure <- Some at;
  { Concrete.at; Concrete.annotation }

let optional_erasure cursor =
  if Cursor.kind cursor = Lex.At then Some (erased cursor) else None

let hidden_open cursor =
  let position = cursor.Cursor.position in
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
        if not (Cursor.adjacent cursor (cursor.Cursor.position - 1)) then
          Cursor.fail cursor "expected adjacent closing instance braces";
        Cursor.expect cursor Lex.Right_brace)

(* [(x)]: a name alone in parentheses. Upstream Agda reads [(x y)] as a
   pattern, not as two binders. *)
let parenthesized_name cursor =
  (match Cursor.raw_kind cursor (cursor.Cursor.position + 1) with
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
      Cursor.adjacent cursor cursor.Cursor.position
      && after (cursor.position + 1)
  | Lex.Left_paren | Lex.Left_brace | Lex.Left_instance -> after cursor.position
  | _ -> false

let qualified_name cursor =
  let first = Cursor.take cursor in
  while
    Cursor.joining_dot cursor
    && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Name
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

let rec expression cursor =
  Cursor.enter cursor;
  let result =
    match Cursor.kind cursor with
    | Lex.Lambda -> lambda cursor
    | Lex.Forall -> forall cursor
    | Lex.At ->
        let erasure = erased cursor in
        let domain = application cursor in
        Cursor.expect cursor Lex.Arrow;
        let codomain = expression cursor in
        Cursor.node cursor erasure.Concrete.at
          (Concrete.Erased_arrow (erasure, domain, codomain))
    | Lex.Keyword when Cursor.word cursor "let" -> let_in cursor
    | Lex.Keyword when Cursor.word cursor "do" -> do_block cursor
    | _ -> (
        if at_typed_binding cursor then
          let first = Cursor.token_at cursor cursor.Cursor.position in
          let bindings = telescope cursor in
          pi_after cursor first telescope bindings
        else
          match parenthesized_declaration cursor with
          | Telescope_declaration (first, declarations) ->
              pi_with_locals cursor first telescope 1
                [ Local_declarations (first, declarations) ]
          | Let_atom first ->
              arrow_after cursor (application_after cursor first)
          | No_declaration -> arrow_after cursor (application cursor))
  in
  Cursor.leave cursor;
  result

and arrow_after cursor left =
  if Cursor.accept cursor Lex.Arrow then
    let right = expression cursor in
    Cursor.node cursor left.Concrete.first (Concrete.Arrow (left, right))
  else left

and telescope cursor =
  let bindings = ref [] in
  while at_typed_binding cursor do
    bindings := typed_bindings cursor !bindings
  done;
  List.rev !bindings

(* Read the declarations once. An [in] continues an expression and a
   closing parenthesis continues the telescope outside it. *)
and parenthesized_declaration cursor =
  if starts_parenthesized cursor "open" then (
    let opening = Cursor.take cursor in
    let declaration = cursor.Cursor.declaration cursor in
    Cursor.expect cursor Lex.Right_paren;
    match declaration.Concrete.decl with
    | Concrete.Open _ -> Telescope_declaration (opening, [ declaration ])
    | _ ->
        Cursor.fail_at declaration.token
          "expected a module opening in the telescope")
  else if starts_parenthesized cursor "let" then (
    let opening = Cursor.take cursor in
    Cursor.enter cursor;
    Cursor.enter cursor;
    let first = Cursor.take cursor in
    let declarations = Cursor.block cursor cursor.declaration in
    let result =
      if Cursor.accept cursor Lex.Right_paren then
        Telescope_declaration (opening, declarations)
      else
        let inner = let_body cursor first declarations in
        Cursor.expect cursor Lex.Right_paren;
        Let_atom (Cursor.node cursor opening (Concrete.Paren inner))
    in
    Cursor.leave cursor;
    Cursor.leave cursor;
    result)
  else No_declaration

and telescope_declaration cursor =
  match parenthesized_declaration cursor with
  | No_declaration -> None
  | Telescope_declaration (first, declarations) ->
      Some (Local_declarations (first, declarations))
  | Let_atom expression ->
      Cursor.fail_at expression.Concrete.first "expected a telescope binding"

and pi_after cursor first read_bindings bindings =
  match telescope_declaration cursor with
  | None ->
      if bindings = [] then Cursor.fail cursor "a quantifier needs a binder";
      Cursor.expect cursor Lex.Arrow;
      let body = expression cursor in
      Cursor.node cursor first (Concrete.Pi (bindings, body))
  | Some local ->
      let count, parts =
        if bindings = [] then (1, [ local ])
        else (2, [ local; Parameters (first, bindings) ])
      in
      pi_with_locals cursor first read_bindings count parts

and pi_with_locals cursor first read_bindings count reversed =
  let depth = cursor.Cursor.depth in
  let rec collect count reversed =
    if count > cursor.max_depth - depth then raise Concrete.Resource_exhausted;
    let start = Cursor.token_at cursor cursor.position in
    let bindings = read_bindings cursor in
    let count, reversed =
      if bindings = [] then (count, reversed)
      else (count + 1, Parameters (start, bindings) :: reversed)
    in
    match telescope_declaration cursor with
    | Some local -> collect (count + 1) (local :: reversed)
    | None -> (count, reversed)
  in
  let count, parts = collect count reversed in
  if count > cursor.max_depth - depth then raise Concrete.Resource_exhausted;
  Cursor.expect cursor Lex.Arrow;
  cursor.depth <- depth + count - 1;
  let body = expression cursor in
  cursor.depth <- depth;
  let expression =
    List.fold_left
      (fun body -> function
        | Parameters (first, bindings) ->
            Cursor.node cursor first (Concrete.Pi (bindings, body))
        | Local_declarations (first, declarations) ->
            Cursor.node cursor first (Concrete.Let (declarations, body)))
      body parts
  in
  { expression with Concrete.first }

and typed_bindings cursor reversed =
  let irrelevant = Cursor.accept cursor Lex.Dot in
  let visibility =
    match Cursor.kind cursor with
    | Lex.Left_paren ->
        ignore (Cursor.take cursor);
        Concrete.Explicit
    | Lex.Left_brace | Lex.Left_instance -> hidden_open cursor
    | _ -> Cursor.fail cursor "expected a binding"
  in
  let erasure, tactic = attributes cursor in
  if
    visibility <> Concrete.Explicit
    && Cursor.kind cursor = Lex.Name
    && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Equals
  then (
    let binding = named_binding cursor visibility in
    close_group cursor visibility;
    { binding with Concrete.irrelevant; Concrete.erasure; Concrete.tactic }
    :: reversed)
  else ordinary_bindings cursor reversed visibility irrelevant erasure tactic

and ordinary_bindings cursor reversed visibility irrelevant erasure tactic =
  let append_names visibility names groups =
    if names = [] then groups else (visibility, List.rev names, None) :: groups
  in
  let rec group_names ~hidden visibility names groups =
    match Cursor.kind cursor with
    | Lex.Colon when not hidden -> append_names visibility names groups
    | (Lex.Right_brace | Lex.Right_instance) when hidden ->
        append_names visibility names groups
    | (Lex.Left_brace | Lex.Left_instance) when visibility = Concrete.Explicit
      ->
        let groups = append_names visibility names groups in
        let inner = hidden_open cursor in
        let groups = group_names ~hidden:true inner [] groups in
        close_group cursor inner;
        group_names ~hidden visibility [] groups
    | Lex.Left_paren ->
        let pattern = Some (atom cursor) in
        let groups =
          (visibility, [], pattern) :: append_names visibility names groups
        in
        group_names ~hidden visibility [] groups
    | Lex.Name when Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.At
      ->
        let name = Cursor.take cursor in
        ignore (Cursor.take cursor);
        let pattern = Some (atom cursor) in
        let groups =
          (visibility, [ name ], pattern)
          :: append_names visibility names groups
        in
        group_names ~hidden visibility [] groups
    | _ -> group_names ~hidden visibility (binder_name cursor :: names) groups
  in
  let groups = group_names ~hidden:false visibility [] [] in
  ignore (Cursor.take cursor);
  let type_ = expression cursor in
  close_group cursor visibility;
  let type_ = Some type_ in
  let prepend reversed (visibility, names, pattern) =
    {
      Concrete.visibility;
      Concrete.names;
      Concrete.type_;
      Concrete.irrelevant;
      Concrete.erasure;
      Concrete.tactic;
      Concrete.pattern;
      Concrete.local = None;
    }
    :: reversed
  in
  match groups with
  | [ group ] -> prepend reversed group
  | _ -> List.fold_left prepend reversed (List.rev groups)

(* [@0], [@erased], and [@(tactic t)] before the names of a binding or a
   field, in any order. *)
and attributes cursor =
  let erasure = ref None and tactic = ref None in
  while Cursor.kind cursor = Lex.At do
    if
      Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Left_paren
      && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Keyword
      && Cursor.matches cursor (cursor.position + 2) "tactic"
    then (
      let at = Cursor.take cursor in
      ignore (Cursor.take cursor);
      ignore (Cursor.take cursor);
      if Option.is_some !tactic then
        Cursor.fail_at at "unsupported syntax: a second tactic attribute";
      let inner = expression cursor in
      Cursor.expect cursor Lex.Right_paren;
      (* The attribute spans from its [@] to its closing parenthesis. *)
      tactic := Some (Cursor.node cursor at (Concrete.Paren inner)))
    else erasure := Some (erased cursor)
  done;
  (!erasure, !tactic)

(* Binders after a lambda or quantifier: names, hidden names, typed groups. *)
and binders ?(lambda_patterns = false) ?(stop_at_let = false) cursor =
  let bindings = ref [] in
  let running = ref true in
  while !running do
    if lambda_patterns && absurd_lambda_visibility cursor <> None then
      running := false
    else if at_typed_binding cursor then
      bindings := typed_bindings cursor !bindings
    else
      match Cursor.kind cursor with
      | Lex.Name
        when lambda_patterns
             && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.At
             && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Left_paren ->
          (* [λ p@(a , b) → …] names the argument and takes it apart. *)
          let name = Cursor.take cursor in
          ignore (Cursor.take cursor);
          let binding = pattern_binding cursor Concrete.Explicit in
          bindings := { binding with Concrete.names = [ name ] } :: !bindings
      | Lex.Name | Lex.Underscore ->
          bindings :=
            free_binding cursor Concrete.Explicit ~irrelevant:false None
            :: !bindings
      | Lex.Left_brace | Lex.Left_instance ->
          let visibility = hidden_open cursor in
          bindings :=
            free_group ~lambda_patterns cursor visibility ~irrelevant:false
              !bindings
      | Lex.Dot -> (
          ignore (Cursor.take cursor);
          match Cursor.kind cursor with
          | Lex.Name | Lex.Underscore ->
              bindings :=
                free_binding cursor Concrete.Explicit ~irrelevant:true None
                :: !bindings
          | Lex.Left_paren ->
              ignore (Cursor.take cursor);
              bindings :=
                free_group cursor Concrete.Explicit ~irrelevant:true !bindings
          | Lex.Left_brace | Lex.Left_instance ->
              let visibility = hidden_open cursor in
              bindings :=
                free_group cursor visibility ~irrelevant:true !bindings
          | _ -> Cursor.fail cursor "expected an irrelevant binder")
      | Lex.Left_paren
        when Cursor.raw_kind cursor (cursor.position + 1) = Lex.At ->
          ignore (Cursor.take cursor);
          bindings :=
            free_group cursor Concrete.Explicit ~irrelevant:false !bindings
      | Lex.Left_paren when Cursor.matches cursor (cursor.position + 1) "open"
        ->
          (* [(open M e)]: left to the module header, which knows
             declarations. *)
          running := false
      | Lex.Left_paren when stop_at_let && starts_parenthesized cursor "let" ->
          running := false
      | Lex.Left_paren when lambda_patterns ->
          bindings := pattern_binding cursor Concrete.Explicit :: !bindings
      | Lex.Left_paren when parenthesized_name cursor ->
          (* [∀ (x) → B] binds [x] like [∀ x → B]. *)
          ignore (Cursor.take cursor);
          bindings :=
            free_group cursor Concrete.Explicit ~irrelevant:false !bindings
      | Lex.Left_paren -> Cursor.unsupported cursor "pattern-matching binder"
      | _ -> running := false
  done;
  List.rev !bindings

and free_binding cursor visibility ~irrelevant erasure =
  {
    Concrete.visibility;
    Concrete.names = [ binder_name cursor ];
    Concrete.type_ = None;
    Concrete.irrelevant;
    Concrete.erasure;
    Concrete.tactic = None;
    Concrete.pattern = None;
    Concrete.local = None;
  }

(* A lambda binder that takes its argument apart: [λ (a , b) → …]. *)
and pattern_binding cursor visibility =
  let pattern = atom cursor in
  {
    Concrete.visibility;
    Concrete.names = [];
    Concrete.type_ = None;
    Concrete.irrelevant = false;
    Concrete.erasure = None;
    Concrete.tactic = None;
    Concrete.pattern = Some pattern;
    Concrete.local = None;
  }

and named_binding cursor visibility =
  let argument = Cursor.take cursor in
  ignore (Cursor.take cursor);
  let name = binder_name cursor in
  let form =
    if Lex.kind cursor.Cursor.tokens name = Lex.Underscore then
      Concrete.Underscore
    else Concrete.Ident
  in
  Cursor.spend cursor;
  Cursor.spend cursor;
  let inner = { Concrete.first = name; Concrete.last = name; Concrete.form } in
  (* [λ {A = X : T} → …] also gives the binder's type. *)
  let type_ =
    if Cursor.accept cursor Lex.Colon then Some (expression cursor) else None
  in
  {
    Concrete.visibility;
    Concrete.names = [ name ];
    Concrete.type_;
    Concrete.irrelevant = false;
    Concrete.erasure = None;
    Concrete.tactic = None;
    (* The argument's name and the binder, for the checker to match. *)
    Concrete.pattern =
      Some
        {
          Concrete.first = argument;
          Concrete.last = name;
          Concrete.form = Concrete.Named (argument, inner);
        };
    Concrete.local = None;
  }

and free_group ?(lambda_patterns = false) cursor visibility ~irrelevant bindings
    =
  let erasure, tactic = attributes cursor in
  let rec read bindings =
    if closes_group cursor visibility then bindings
    else if
      lambda_patterns && (not irrelevant) && erasure = None
      && Cursor.kind cursor = Lex.Left_paren
    then read (pattern_binding cursor visibility :: bindings)
    else if
      (not irrelevant) && erasure = None && tactic = None
      && visibility <> Concrete.Explicit
      && Cursor.kind cursor = Lex.Name
      && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Equals
    then
      (* [λ {A = X} → …] binds the hidden argument named [A] as [X]; it
         stands alone in its braces. *)
      named_binding cursor visibility :: bindings
    else
      read
        ({
           (free_binding cursor visibility ~irrelevant erasure) with
           Concrete.tactic;
         }
        :: bindings)
  in
  let group = read bindings in
  close_group cursor visibility;
  if group == bindings then Cursor.fail cursor "expected a hidden binder name";
  group

and forall cursor =
  let first = Cursor.take cursor in
  let quantified = binders ~stop_at_let:true ~lambda_patterns:false in
  let bindings = quantified cursor in
  pi_after cursor first quantified bindings

and extended_lambda_follows cursor =
  (* A colon at the top level starts a hidden binder's type. Otherwise a
     clause has a top-level arrow or contains an absurd pattern, which may
     be nested inside a constructor pattern. *)
  let depth = ref 0 in
  let position = ref (cursor.Cursor.position + 1) in
  let found = ref false in
  let running = ref true in
  while !running && not !found do
    (match Cursor.raw_kind cursor !position with
    | Lex.End -> running := false
    | Lex.Colon when !depth = 0 -> running := false
    | Lex.Left_paren
      when Cursor.raw_kind cursor (!position + 1) = Lex.Right_paren ->
        found := true
    | Lex.Left_paren | Lex.Left_brace -> incr depth
    | Lex.Right_paren -> decr depth
    | Lex.Left_instance -> depth := !depth + 2
    | Lex.Right_instance -> depth := !depth - 2
    | Lex.Right_brace -> if !depth = 0 then running := false else decr depth
    | Lex.Arrow -> if !depth = 0 then found := true
    | _ -> ());
    incr position
  done;
  !found

and lambda_clause cursor ~closing =
  let patterns = ref [] in
  while starts_atom cursor do
    patterns := atom cursor :: !patterns
  done;
  if !patterns = [] then Cursor.fail cursor "expected a lambda clause pattern";
  (* An absurd clause has no arrow. In a [λ where] block it also ends where
     an enclosing delimiter closes the layout, as in [(λ where ())]. *)
  let ends_clause () =
    match Cursor.kind cursor with
    | Lex.Semicolon | Lex.End -> true
    | Lex.Right_paren | Lex.Right_brace | Lex.Right_instance ->
        closing = Lex.End || Cursor.kind cursor = closing
    | other -> other = closing
  in
  let body =
    if Cursor.accept cursor Lex.Arrow then Some (expression cursor)
    else if ends_clause () then None
    else Cursor.fail cursor "expected a lambda clause arrow"
  in
  { Concrete.patterns = List.rev !patterns; Concrete.body; local_where = None }

and lambda cursor =
  let first = Cursor.take cursor in
  let erasure = optional_erasure cursor in
  (* On an absurd lambda every attribute is ignored. A lambda with
     clauses keeps the first one and warns once for the rest. *)
  let rec more reversed =
    match optional_erasure cursor with
    | Some quantity -> more (quantity.Concrete.at :: reversed)
    | None -> List.rev reversed
  in
  let extras = if erasure = None then [] else more [] in
  let repeated () =
    match extras with
    | [] -> ()
    | token :: _ ->
        cursor.Cursor.ignored_attributes <-
          Concrete.Repeated_erasure token :: cursor.ignored_attributes
  in
  if Cursor.kind cursor = Lex.Left_brace && extended_lambda_follows cursor then (
    repeated ();
    ignore (Cursor.take cursor);
    let clauses = ref [ lambda_clause cursor ~closing:Lex.Right_brace ] in
    while Cursor.accept cursor Lex.Semicolon do
      clauses := lambda_clause cursor ~closing:Lex.Right_brace :: !clauses
    done;
    Cursor.expect cursor Lex.Right_brace;
    Cursor.node cursor first (Concrete.Ext_lambda (erasure, List.rev !clauses)))
  else if Cursor.accept_keyword cursor "where" then (
    repeated ();
    let clauses = Cursor.block cursor (lambda_clause ~closing:Lex.End) in
    if clauses = [] then Cursor.fail cursor "expected lambda clauses";
    Cursor.node cursor first (Concrete.Ext_lambda (erasure, clauses)))
  else if
    Cursor.kind cursor = Lex.Left_paren
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Right_paren
  then (
    Option.iter
      (fun quantity ->
        List.iter
          (fun token ->
            cursor.ignored_attributes <-
              Concrete.Absurd_attribute token :: cursor.ignored_attributes)
          (quantity.Concrete.at :: extras))
      erasure;
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first (Concrete.Absurd_lambda Concrete.Explicit))
  else if erasure <> None then
    Cursor.fail cursor "an erased pattern-matching lambda needs clauses"
  else if
    Cursor.kind cursor = Lex.Left_brace
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Right_brace
  then (
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first (Concrete.Absurd_lambda Concrete.Implicit))
  else
    let bindings = binders ~lambda_patterns:true cursor in
    if bindings = [] then Cursor.fail cursor "a lambda needs a binder";
    (* [λ x ()] binds [x] and is then absurd in its next argument. *)
    let body =
      match absurd_lambda_visibility cursor with
      | Some visibility ->
          let absurd = Cursor.take cursor in
          ignore (Cursor.take cursor);
          Cursor.node cursor absurd (Concrete.Absurd_lambda visibility)
      | None ->
          Cursor.expect cursor Lex.Arrow;
          expression cursor
    in
    Cursor.node cursor first (Concrete.Lambda (bindings, body))

and absurd_lambda_visibility cursor =
  let closes delimiter =
    Cursor.raw_kind cursor (cursor.Cursor.position + 1) = delimiter
  in
  match Cursor.kind cursor with
  | Lex.Left_paren when closes Lex.Right_paren -> Some Concrete.Explicit
  | Lex.Left_brace when closes Lex.Right_brace -> Some Concrete.Implicit
  | _ -> None

and let_in cursor =
  let first = Cursor.take cursor in
  let declarations = Cursor.block cursor cursor.Cursor.declaration in
  let_body cursor first declarations

and let_body cursor first declarations =
  if not (Cursor.accept_keyword cursor "in") then
    Cursor.fail cursor "expected in";
  let body = expression cursor in
  Cursor.node cursor first (Concrete.Let (declarations, body))

and do_block cursor =
  let first = Cursor.take cursor in
  if Cursor.kind cursor = Lex.Left_brace then
    Cursor.unsupported cursor "explicit braces in a do block";
  let depth = cursor.Cursor.depth in
  (* Each preceding statement introduces a continuation around the rest
     of the block. Keep that depth in force when parsing a nested block. *)
  let statement cursor =
    let statement = do_statement cursor in
    cursor.Cursor.depth <- cursor.Cursor.depth + 1;
    statement
  in
  let statements = Cursor.block cursor statement in
  cursor.depth <- depth;
  let rec visible_absurd pattern =
    match pattern.Concrete.form with
    | Concrete.Absurd -> true
    | Concrete.Paren inner | Concrete.As (_, inner) -> visible_absurd inner
    | _ -> false
  in
  match List.rev statements with
  | Concrete.Do_then result :: statements ->
      Cursor.node cursor first
        (Concrete.Do (List.rev statements, Concrete.Do_result result))
  | Concrete.Do_match { pattern; arrow; value; alternatives = [] } :: statements
    when visible_absurd pattern ->
      Cursor.node cursor first
        (Concrete.Do
           (List.rev statements, Concrete.Do_absurd { pattern; arrow; value }))
  | (Concrete.Do_bind { arrow; _ } | Concrete.Do_match { arrow; _ }) :: _ ->
      Cursor.fail_at arrow
        "a do block must end with an expression or an absurd match"
  | Concrete.Do_let (token, _) :: _ ->
      Cursor.fail_at token
        "a do block must end with an expression or an absurd match"
  | [] -> Cursor.fail cursor "a do block needs a statement"

and do_statement cursor =
  if Cursor.keyword cursor "let" then
    let first = Cursor.take cursor in
    let declarations = Cursor.block cursor cursor.Cursor.declaration in
    if Cursor.keyword cursor "in" then
      (* [let ds in e] is an ordinary expression statement. *)
      Concrete.Do_then (let_body cursor first declarations)
    else (
      if declarations = [] then Cursor.fail cursor "expected a declaration";
      Concrete.Do_let (first, declarations))
  else do_statement_after_let cursor

and do_statement_after_let cursor =
  let statement = do_bind cursor in
  if Cursor.keyword cursor "where" then (
    let where = Cursor.take cursor in
    (* Each alternative matches the one bound value: [suc k → e] is the
       pattern [suc k], not two arguments. *)
    let alternative cursor =
      match lambda_clause cursor ~closing:Lex.End with
      | { Concrete.patterns = first :: _ :: _ as atoms; _ } as clause ->
          let last = List.nth atoms (List.length atoms - 1) in
          Cursor.spend cursor;
          {
            clause with
            Concrete.patterns =
              [
                {
                  Concrete.first = first.Concrete.first;
                  Concrete.last = last.Concrete.last;
                  Concrete.form = Concrete.Raw_app atoms;
                };
              ];
          }
      | clause -> clause
    in
    let alternatives = Cursor.block cursor alternative in
    if alternatives = [] then Cursor.fail cursor "expected lambda clauses";
    match statement with
    | Concrete.Do_bind { name; arrow; value } ->
        let form =
          if Lex.kind cursor.Cursor.tokens name = Lex.Underscore then
            Concrete.Underscore
          else Concrete.Ident
        in
        Cursor.spend cursor;
        let pattern =
          { Concrete.first = name; Concrete.last = name; Concrete.form }
        in
        Concrete.Do_match { pattern; arrow; value; alternatives }
    | Concrete.Do_match bind -> Concrete.Do_match { bind with alternatives }
    | Concrete.Do_then _ | Concrete.Do_let _ ->
        Cursor.fail_at where "a where block in a do block needs a bind")
  else statement

and do_bind cursor =
  let statement = expression cursor in
  let arrow (expr : Concrete.expr) =
    expr.Concrete.first = expr.last
    &&
    let tokens = cursor.Cursor.tokens in
    Lex.matches tokens expr.first "←" || Lex.matches tokens expr.first "<-"
  in
  let bound_value (separator : Concrete.expr) = function
    | [] ->
        Cursor.fail_at separator.Concrete.first "a do bind needs an expression"
    | [ value ] -> value
    | first :: _ as rest ->
        Cursor.node cursor first.Concrete.first (Concrete.Raw_app rest)
  in
  match statement.Concrete.form with
  | Concrete.Raw_app atoms -> (
      match List.find_opt arrow atoms with
      | None -> Concrete.Do_then statement
      | Some separator -> (
          match atoms with
          | {
              Concrete.first = name;
              Concrete.last;
              Concrete.form = Concrete.Ident | Concrete.Underscore;
            }
            :: delimiter :: rest
            when name = last && delimiter == separator ->
              Concrete.Do_bind
                {
                  name;
                  arrow = separator.Concrete.first;
                  value = bound_value separator rest;
                }
          | first :: _ when first != separator ->
              let rec split pattern = function
                | atom :: rest when atom == separator -> (List.rev pattern, rest)
                | atom :: rest -> split (atom :: pattern) rest
                | [] -> (List.rev pattern, [])
              in
              let pattern, rest = split [] atoms in
              let pattern =
                match pattern with
                | [ pattern ] -> pattern
                | _ ->
                    let last = List.nth pattern (List.length pattern - 1) in
                    Cursor.spend cursor;
                    {
                      Concrete.first = first.Concrete.first;
                      Concrete.last = last.Concrete.last;
                      Concrete.form = Concrete.Raw_app pattern;
                    }
              in
              Concrete.Do_match
                {
                  pattern;
                  arrow = separator.first;
                  value = bound_value separator rest;
                  alternatives = [];
                }
          | _ -> Cursor.fail_at separator.first "a do bind needs a pattern"))
  | _ -> Concrete.Do_then statement

and application cursor =
  if starts_tail cursor then expression cursor
  else if not (starts_atom cursor) then
    Cursor.fail cursor "expected an expression"
  else application_after cursor (atom cursor)

and application_after cursor first =
  if not (starts_atom cursor || starts_tail cursor) then first
  else
    let atoms = ref [ first ] in
    let running = ref true in
    while !running do
      if starts_atom cursor then atoms := atom cursor :: !atoms
      else if starts_tail cursor then (
        atoms := expression cursor :: !atoms;
        running := false)
      else running := false
    done;
    Cursor.node cursor first.Concrete.first (Concrete.Raw_app (List.rev !atoms))

and atom cursor =
  Cursor.enter cursor;
  let first = Cursor.token_at cursor cursor.Cursor.position in
  let result =
    match Cursor.kind cursor with
    | Lex.Name when Cursor.matches cursor cursor.position "⦇⦈" ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first (Concrete.Idiom [])
    | Lex.Name when Cursor.word cursor "⦇" ->
        ignore (Cursor.take cursor);
        idiom_branches cursor first ~ascii:false
    | Lex.Name when Cursor.word cursor "…" ->
        (* Agda reserves […] as the spelling of [...]. *)
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Ellipsis
    | Lex.Name ->
        let name = qualified_name cursor in
        if Cursor.kind cursor = Lex.At && name.Concrete.first = name.last then (
          ignore (Cursor.take cursor);
          let pattern = atom cursor in
          Cursor.node cursor first (Concrete.As (name.first, pattern)))
        else name
    | Lex.Underscore ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Underscore
    | Lex.Hole ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Question
    | Lex.Exponent ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Float
    | Lex.Decimal | Lex.Natural | Lex.Negative | Lex.String | Lex.Character ->
        literal cursor first
    | Lex.Left_paren when starts_ascii_idiom cursor ->
        ignore (Cursor.take cursor);
        ignore (Cursor.take cursor);
        if
          Cursor.adjacent cursor (cursor.position - 1)
          && Cursor.accept cursor Lex.Right_paren
        then Cursor.node cursor first (Concrete.Idiom [])
        else idiom_branches cursor first ~ascii:true
    | Lex.Left_paren -> parenthesized cursor first
    | Lex.Left_brace | Lex.Left_instance ->
        let visibility = hidden_open cursor in
        let inner =
          if closes_group cursor visibility then
            {
              Concrete.first;
              Concrete.last = first;
              Concrete.form = Concrete.Absurd;
            }
          else braced cursor
        in
        close_group cursor visibility;
        let form =
          if visibility = Concrete.Instance then Concrete.Double_braces inner
          else Concrete.Braces inner
        in
        Cursor.node cursor first form
    | Lex.Dot -> dotted cursor first
    | Lex.Markup_open -> html cursor first
    | Lex.Keyword when Cursor.word cursor "record" -> record cursor first
    | Lex.Keyword when reflection_keyword cursor ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Quote
    | _ -> Cursor.fail cursor "expected an expression"
  in
  Cursor.leave cursor;
  result

(* [html⟦ … ⟧]: one markup node. Markup has no layout, so every token up to
   [⟧] belongs to it whatever its column; a splice's own blocks still
   follow their columns. *)
and html cursor first =
  let indent = cursor.Cursor.indent in
  cursor.indent <- 0;
  ignore (Cursor.take cursor);
  let nodes = markup_children cursor in
  if Cursor.kind cursor <> Lex.Markup_close then
    Cursor.fail cursor
      (match Cursor.kind cursor with
      | Lex.End_tag_open -> "a closing tag without its element"
      | _ -> "expected ⟧ to close html⟦");
  ignore (Cursor.take cursor);
  cursor.indent <- indent;
  match nodes with
  | [ node ] -> Cursor.node cursor first (Concrete.Html node)
  | [] -> Cursor.fail_at first "html⟦ ⟧ needs an element between its brackets"
  | _ :: (second : Concrete.markup) :: _ ->
      Cursor.fail_at second.markup_first
        "html⟦ … ⟧ holds one element: wrap these nodes in one element"

and markup_node cursor first node =
  Cursor.spend cursor;
  {
    Concrete.markup_first = first;
    markup_last = Cursor.token_at cursor (cursor.Cursor.position - 1);
    node;
  }

(* Children up to a closing tag or [⟧]. *)
and markup_children cursor =
  let rec gather reversed =
    let first = Cursor.token_at cursor cursor.Cursor.position in
    match Cursor.kind cursor with
    | Lex.Markup_text -> (
        ignore (Cursor.take cursor);
        match Lex.literal cursor.Cursor.tokens first with
        | Ok (Lex.Text "") -> gather reversed
        | _ ->
            gather
              (markup_node cursor first (Concrete.Html_text first) :: reversed))
    | Lex.Tag_open -> gather (markup_element cursor :: reversed)
    | Lex.Left_brace -> gather (braced_markup cursor :: reversed)
    | _ -> List.rev reversed
  in
  Cursor.enter cursor;
  let children = gather [] in
  Cursor.leave cursor;
  children

and markup_element cursor =
  let first = Cursor.take cursor in
  if Cursor.kind cursor = Lex.Tag_close then markup_fragment cursor first
  else
    let tag =
      match Cursor.kind cursor with
      | Lex.Name -> Cursor.take cursor
      | _ -> Cursor.fail cursor "expected a tag name after <"
    in
    let rec attributes reversed =
      match Cursor.kind cursor with
      | Lex.Name ->
          let attribute = Cursor.take cursor in
          let value =
            if not (Cursor.accept cursor Lex.Equals) then Concrete.Html_bare
            else
              match Cursor.kind cursor with
              | Lex.String -> Concrete.Html_quoted (Cursor.take cursor)
              | Lex.Left_brace -> Concrete.Html_braced (braced_markup cursor)
              | _ ->
                  Cursor.fail cursor
                    "expected a string or {…} as the value of the attribute"
          in
          attributes ({ Concrete.attribute; value } :: reversed)
      | _ -> List.rev reversed
    in
    let attributes = attributes [] in
    let element children =
      markup_node cursor first
        (Concrete.Html_element { tag; attributes; children })
    in
    match Cursor.kind cursor with
    | Lex.Self_close ->
        ignore (Cursor.take cursor);
        element None
    | Lex.Tag_close -> (
        ignore (Cursor.take cursor);
        let children = markup_children cursor in
        let name = Lex.text cursor.Cursor.tokens tag in
        match Cursor.kind cursor with
        | Lex.End_tag_open ->
            ignore (Cursor.take cursor);
            (match Cursor.kind cursor with
            | Lex.Name ->
                let closing = Cursor.take cursor in
                if not (Lex.matches cursor.Cursor.tokens closing name) then
                  Cursor.fail_at closing
                    (Printf.sprintf
                       "closing tag </%s> does not match <%s> at line %d, \
                        column %d"
                       (Lex.text cursor.Cursor.tokens closing)
                       name
                       (Lex.line cursor.Cursor.tokens tag)
                       (Lex.column cursor.Cursor.tokens tag))
            | _ -> Cursor.fail cursor ("expected " ^ name ^ " after </"));
            if not (Cursor.accept cursor Lex.Tag_close) then
              Cursor.fail cursor "expected > to end the closing tag";
            element (Some children)
        | _ ->
            Cursor.fail_at tag
              (Printf.sprintf "element <%s> is not closed: expected </%s>" name
                 name))
    | _ -> Cursor.fail cursor "expected >, />, or an attribute in the tag"

(* [<>…</>]: children closed by [</>]. *)
and markup_fragment cursor first =
  ignore (Cursor.take cursor);
  let children = markup_children cursor in
  (match Cursor.kind cursor with
  | Lex.End_tag_open -> (
      ignore (Cursor.take cursor);
      match Cursor.kind cursor with
      | Lex.Tag_close -> ignore (Cursor.take cursor)
      | Lex.Name ->
          Cursor.fail cursor
            (Printf.sprintf "closing tag </%s> does not match <>"
               (Lex.text cursor.Cursor.tokens
                  (Cursor.token_at cursor cursor.Cursor.position)))
      | _ -> Cursor.fail cursor "expected > to end the closing tag")
  | _ -> Cursor.fail_at first "fragment <> is not closed: expected </>");
  markup_node cursor first (Concrete.Html_fragment children)

(* [{e}] or [{<t …>…</t>}]. *)
and braced_markup cursor =
  let first = Cursor.take cursor in
  let node =
    match Cursor.kind cursor with
    | Lex.Tag_open -> Concrete.Html_nested (markup_element cursor)
    | Lex.Right_brace ->
        Cursor.fail cursor "expected an expression between { and }"
    | _ -> Concrete.Html_splice (expression cursor)
  in
  if not (Cursor.accept cursor Lex.Right_brace) then
    Cursor.fail cursor "expected } to close the splice";
  markup_node cursor first node

(* A numeral or a string or character literal. [0.5] is a float: the digits,
   the point, and the fraction. *)
and literal cursor first =
  let kind = Cursor.kind cursor in
  ignore (Cursor.take cursor);
  if
    Cursor.fraction_follows cursor
    && (kind = Lex.Decimal
       || kind = Lex.Negative
          && String.for_all
               (function '-' | '0' .. '9' -> true | _ -> false)
               (Lex.text cursor.Cursor.tokens first))
  then (
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first Concrete.Float)
  else Cursor.node cursor first Concrete.Literal

(* [()], [(e)], or the face constraint [(i = j)]. *)
and parenthesized cursor first =
  ignore (Cursor.take cursor);
  if Cursor.accept cursor Lex.Right_paren then
    Cursor.node cursor first Concrete.Absurd
  else
    let inner = expression cursor in
    let inner =
      if Cursor.accept cursor Lex.Equals then (
        let value = expression cursor in
        Cursor.spend cursor;
        {
          Concrete.first = inner.Concrete.first;
          Concrete.last = value.Concrete.last;
          Concrete.form = Concrete.Equal (inner, value);
        })
      else inner
    in
    Cursor.expect cursor Lex.Right_paren;
    Cursor.node cursor first (Concrete.Paren inner)

(* The ellipsis [...] written as three adjacent dots, or a dotted term [.e]. *)
and dotted cursor first =
  if
    Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Dot
    && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Dot
    && Cursor.adjacent cursor cursor.position
    && Cursor.adjacent cursor (cursor.position + 1)
  then (
    cursor.position <- cursor.position + 3;
    Cursor.node cursor first Concrete.Ellipsis)
  else (
    ignore (Cursor.take cursor);
    if not (starts_atom cursor) then Cursor.fail cursor "expected a dotted term";
    let inner = atom cursor in
    Cursor.node cursor first (Concrete.Dot inner))

and idiom_branches cursor first ~ascii =
  let closes = if ascii then closes_ascii_idiom else closes_idiom in
  let expected =
    if ascii then "expected |) to close the idiom bracket"
    else "expected ⦈ to close the idiom bracket"
  in
  let rec needs_parens expression =
    match expression.Concrete.form with
    | Concrete.Lambda _ | Concrete.Absurd_lambda _ | Concrete.Ext_lambda _
    | Concrete.Pi _ | Concrete.Let _ | Concrete.Do _ ->
        true
    | Concrete.Raw_app atoms -> List.exists needs_parens atoms
    | _ -> false
  in
  let rec gather reversed =
    let alternative = application cursor in
    let reversed = alternative :: reversed in
    if closes cursor then (
      ignore (Cursor.take cursor);
      if ascii then ignore (Cursor.take cursor);
      Cursor.node cursor first (Concrete.Idiom (List.rev reversed)))
    else if
      Cursor.kind cursor = Lex.Bar
      && Cursor.raw_kind cursor (cursor.Cursor.position + 1) <> Lex.Right_paren
    then (
      if needs_parens alternative then
        Cursor.fail cursor
          "parenthesize this expression before the next idiom alternative";
      ignore (Cursor.take cursor);
      gather reversed)
    else Cursor.fail cursor expected
  in
  gather []

and record cursor first =
  ignore (Cursor.take cursor);
  let base =
    match Cursor.kind cursor with
    | Lex.Left_brace -> None
    | Lex.Left_instance -> Cursor.fail cursor "expected a record update base"
    | _ -> Some (atom cursor)
  in
  Cursor.expect cursor Lex.Left_brace;
  let fields = ref [] in
  let modules = ref [] in
  while Cursor.kind cursor <> Lex.Right_brace do
    if Cursor.kind cursor <> Lex.Name then
      Cursor.fail cursor "expected a record field or module name";
    (if Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Equals then (
       let field = Cursor.take cursor in
       Cursor.expect cursor Lex.Equals;
       let value = expression cursor in
       fields := (field, value) :: !fields)
     else
       let name = qualified_name cursor in
       if Cursor.kind cursor = Lex.Equals then
         Cursor.fail_at name.Concrete.first "expected an unqualified field name";
       if Option.is_some base then
         Cursor.fail_at name.first
           "expected a field assignment in a record update";
       let arguments = module_arguments cursor in
       let directive = Directives.directive cursor in
       modules :=
         { Concrete.module_name = name; Concrete.arguments; Concrete.directive }
         :: !modules);
    if Cursor.kind cursor <> Lex.Right_brace then
      Cursor.expect cursor Lex.Semicolon
  done;
  ignore (Cursor.take cursor);
  let fields = List.rev !fields in
  let form =
    match (base, !modules) with
    | Some original, _ -> Concrete.Record_update (original, fields)
    | None, [] -> Concrete.Record_expr fields
    | None, modules -> Concrete.Record_from_modules (fields, List.rev modules)
  in
  Cursor.node cursor first form

and braced cursor =
  let first = Cursor.token_at cursor cursor.Cursor.position in
  let inner = expression cursor in
  if Cursor.kind cursor = Lex.Equals then
    match inner.Concrete.form with
    | Concrete.Ident when inner.first = inner.last ->
        ignore (Cursor.take cursor);
        let value = expression cursor in
        Cursor.node cursor first (Concrete.Named (inner.first, value))
    | _ -> Cursor.fail cursor "expected a named argument"
  else inner

and module_arguments cursor = List.rev (reversed_module_arguments cursor)

and reversed_module_arguments ?(import = false) cursor =
  let arguments = ref [] in
  while starts_atom cursor && not (import && ends_with_alias cursor) do
    arguments := atom cursor :: !arguments
  done;
  !arguments

(* Avoid building two transient expression nodes when a simple alias
   ends the declaration. Other suffixes are classified after parsing. *)
and ends_with_alias cursor =
  Cursor.word cursor "as"
  &&
  let target = cursor.Cursor.position + 1 in
  Cursor.visible cursor target
  && (not (Cursor.visible cursor (target + 1)))
  &&
  match Cursor.raw_kind cursor target with
  | Lex.Name ->
      not
        (Cursor.matches cursor target "⦇"
        || Cursor.matches cursor target "⦈"
        || Cursor.matches cursor target "⦇⦈"
        || Cursor.matches cursor target "…")
  | Lex.Underscore -> true
  | _ -> false

and parameters cursor =
  (* Declaration telescopes also allow bare and hidden untyped names. A
     module's telescope continues after [(let open M e)]. *)
  binders ~stop_at_let:true cursor
