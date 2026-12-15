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
               (Lex.text cursor.Cursor.tokens first))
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
let dotted ~atom cursor first =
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
    if not (Grammar_tokens.starts_atom cursor) then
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
    (if Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Equals then (
       let field = Cursor.take cursor in
       Cursor.expect cursor Lex.Equals;
       let value = expression cursor in
       fields := (field, value) :: !fields)
     else
       let name = Grammar_tokens.qualified_name cursor in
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

let braced ~expression cursor =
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
