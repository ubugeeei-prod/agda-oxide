module Tokens = Grammar_tokens

(* A numeral or a string or character literal. [0.5] is a float: the digits,
   the point, and the fraction. *)
let literal cursor first =
  let kind = Cursor.kind cursor in
  ignore (Cursor.take cursor);
  if
    Cursor.fraction_follows cursor
    && (kind = Lex.Decimal
       || kind = Lex.Negative
          && String.for_all
               (function '-' | '0' .. '9' -> true | _ -> false)
               (Lex.text cursor.tokens first))
  then (
    ignore (Cursor.take cursor);
    ignore (Cursor.take cursor);
    Cursor.node cursor first Concrete.Float)
  else Cursor.node cursor first Concrete.Literal

(* [()], [(e)], or the face constraint [(i = j)]. *)
let parenthesized ~expression cursor first =
  ignore (Cursor.take cursor);
  if Cursor.accept cursor Lex.Right_paren then
    Cursor.node cursor first Concrete.Absurd
  else
    let inner : Concrete.expr = expression cursor in
    let inner =
      if Cursor.accept cursor Lex.Equals then (
        let value = expression cursor in
        Cursor.spend cursor;
        {
          Concrete.first = inner.first;
          last = value.last;
          form = Concrete.Equal (inner, value);
        })
      else inner
    in
    Cursor.expect cursor Lex.Right_paren;
    Cursor.node cursor first (Concrete.Paren inner)

(* The ellipsis [...] written as three adjacent dots, or a dotted term [.e]. *)
let dotted ~atom cursor first =
  if
    Cursor.raw_kind cursor (cursor.position + 1) = Lex.Dot
    && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Dot
    && Cursor.adjacent cursor cursor.position
    && Cursor.adjacent cursor (cursor.position + 1)
  then (
    cursor.position <- cursor.position + 3;
    Cursor.node cursor first Concrete.Ellipsis)
  else (
    ignore (Cursor.take cursor);
    if not (Tokens.starts_atom cursor) then
      Cursor.fail cursor "expected a dotted term";
    let inner = atom cursor in
    Cursor.node cursor first (Concrete.Dot inner))

let record ~atom ~expression ~module_arguments cursor first =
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
    (if Cursor.raw_kind cursor (cursor.position + 1) = Lex.Equals then (
       let field = Cursor.take cursor in
       Cursor.expect cursor Lex.Equals;
       let value = expression cursor in
       fields := (field, value) :: !fields)
     else
       let name = Tokens.qualified_name cursor in
       if Cursor.kind cursor = Lex.Equals then
         Cursor.fail_at name.first "expected an unqualified field name";
       if Option.is_some base then
         Cursor.fail_at name.first
           "expected a field assignment in a record update";
       let arguments = module_arguments cursor in
       let directive = Directives.directive cursor in
       modules :=
         { Concrete.module_name = name; arguments; directive } :: !modules);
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

let braced ~expression (cursor : Cursor.cursor) =
  let first = Cursor.token_at cursor cursor.position in
  let inner : Concrete.expr = expression cursor in
  if Cursor.kind cursor = Lex.Equals then
    match inner.form with
    | Concrete.Ident when inner.first = inner.last ->
        ignore (Cursor.take cursor);
        let value = expression cursor in
        Cursor.node cursor first (Concrete.Named (inner.first, value))
    | _ -> Cursor.fail cursor "expected a named argument"
  else inner

(* A form that extends as far as possible would swallow the next bar. *)
let rec needs_parentheses (expression : Concrete.expr) =
  match expression.form with
  | Lambda _ | Absurd_lambda _ | Ext_lambda _ | Pi _ | Let _ | Do _ -> true
  | Raw_app atoms -> List.exists needs_parentheses atoms
  | _ -> false

(* The alternatives of [⦇ f a | g b ⦈] and its closing bracket, which is [|)]
   when [ascii]. *)
let idiom_branches ~application cursor first ~ascii =
  let closes, expected =
    if ascii then
      (Tokens.closes_ascii_idiom, "expected |) to close the idiom bracket")
    else (Tokens.closes_idiom, "expected ⦈ to close the idiom bracket")
  in
  let at_separator () =
    Cursor.kind cursor = Lex.Bar
    && Cursor.raw_kind cursor (cursor.position + 1) <> Lex.Right_paren
  in
  let rec gather reversed =
    let alternative = application cursor in
    let reversed = alternative :: reversed in
    if closes cursor then (
      ignore (Cursor.take cursor);
      if ascii then ignore (Cursor.take cursor);
      Cursor.node cursor first (Concrete.Idiom (List.rev reversed)))
    else if not (at_separator ()) then Cursor.fail cursor expected
    else if needs_parentheses alternative then
      Cursor.fail cursor
        "parenthesize this expression before the next idiom alternative"
    else (
      ignore (Cursor.take cursor);
      gather reversed)
  in
  gather []

(* [⦇ … ⦈], [(| … |)], or the empty [(|)], from its opening bracket. *)
let idiom ~application cursor first ~ascii =
  ignore (Cursor.take cursor);
  if ascii then ignore (Cursor.take cursor);
  if
    ascii
    && Cursor.adjacent cursor (cursor.position - 1)
    && Cursor.accept cursor Lex.Right_paren
  then Cursor.node cursor first (Concrete.Idiom [])
  else idiom_branches ~application cursor first ~ascii

(* [{e}], [{{e}}], or the absurd [{}]. *)
let hidden_argument ~expression cursor first =
  let visibility = Tokens.hidden_open cursor in
  let inner : Concrete.expr =
    if Tokens.closes_group cursor visibility then
      { first; last = first; form = Absurd }
    else braced ~expression cursor
  in
  Tokens.close_group cursor visibility;
  Cursor.node cursor first
    (if visibility = Instance then Double_braces inner else Braces inner)

(* A name, or the pattern [x@p] that names what [p] matches. *)
let name_or_alias ~atom cursor first =
  let name : Concrete.expr = Tokens.qualified_name cursor in
  if Cursor.kind cursor = Lex.At && name.first = name.last then (
    ignore (Cursor.take cursor);
    let pattern = atom cursor in
    Cursor.node cursor first (Concrete.As (name.first, pattern)))
  else name
