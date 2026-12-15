let hidden_pattern_parameter cursor =
  let visibility = Grammar.hidden_open cursor in
  let require_name () =
    if Cursor.kind cursor <> Lex.Name then
      Cursor.fail cursor "expected the name of a parameter"
  in
  require_name ();
  let first = Cursor.take cursor in
  (* In [{x = x}], the first name is a label. Check the second name before
     consuming it so that a rename points at the offending token. *)
  let parameter =
    if visibility = Concrete.Implicit && Cursor.accept cursor Lex.Equals then (
      require_name ();
      if not (Cursor.word cursor (Lex.text cursor.tokens first)) then
        Cursor.fail cursor "a pattern synonym parameter cannot be renamed";
      Cursor.take cursor)
    else first
  in
  Grammar.close_group cursor visibility;
  (parameter, visibility)

(* A bare [pattern] is a record directive. Leave an explicit separator
   for the enclosing block, just as for a layout boundary. *)
let pattern_synonym cursor first =
  ignore (Cursor.take cursor);
  match Cursor.kind cursor with
  | Lex.End | Lex.Semicolon ->
      { Concrete.token = first; decl = Concrete.Record_directive first }
  | _ ->
      let name = Cursor.name cursor in
      let parameters = ref [] in
      let running = ref true in
      while !running do
        match Cursor.kind cursor with
        | Lex.Name ->
            parameters := (Cursor.take cursor, Concrete.Explicit) :: !parameters
        | Lex.Left_brace | Lex.Left_instance ->
            parameters := hidden_pattern_parameter cursor :: !parameters
        | _ -> running := false
      done;
      Cursor.expect cursor Lex.Equals;
      let body = Grammar.expression cursor in
      {
        Concrete.token = first;
        decl =
          Concrete.Pattern_synonym
            { name; parameters = List.rev !parameters; body };
      }

(* [syntax f x (λ y → B) = notation]: the notation of [f], with holes for
   its arguments and binders over them. *)
let syntax cursor first =
  ignore (Cursor.take cursor);
  let name = Cursor.name cursor in
  (* Agda: a syntax declaration is for a name with one name part. *)
  if String.contains (Lex.text cursor.tokens name) '_' then
    Cursor.fail_at name
      "syntax declarations are allowed only for simple names (without holes)";
  let hole () =
    if Cursor.kind cursor <> Lex.Name then
      Cursor.fail cursor "expected the name of a hole";
    Cursor.take cursor
  in
  let binding () =
    Cursor.expect cursor Lex.Lambda;
    let binders = ref [] in
    while
      Cursor.kind cursor = Lex.Name || Cursor.kind cursor = Lex.Underscore
    do
      binders := Cursor.take cursor :: !binders
    done;
    if !binders = [] then Cursor.fail cursor "expected a binder name";
    Cursor.expect cursor Lex.Arrow;
    (List.rev !binders, hole ())
  in
  let arguments = ref [] in
  while Cursor.kind cursor <> Lex.Equals do
    let syntax_visibility, syntax_label, (syntax_binders, syntax_body) =
      match Cursor.kind cursor with
      | Lex.Name | Lex.Underscore ->
          (Concrete.Explicit, None, ([], Cursor.take cursor))
      | Lex.Left_paren ->
          ignore (Cursor.take cursor);
          let argument = binding () in
          Cursor.expect cursor Lex.Right_paren;
          (Concrete.Explicit, None, argument)
      | (Lex.Left_brace | Lex.Left_instance) as opening ->
          (* In syntax declarations Agda uses single-token instance
             delimiters. A label names the parameter, not a hole. *)
          let visibility, closing =
            if opening = Lex.Left_brace then (Concrete.Implicit, Lex.Right_brace)
            else (Concrete.Instance, Lex.Right_instance)
          in
          ignore (Cursor.take cursor);
          let label =
            if
              Cursor.kind cursor = Lex.Name
              && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Equals
            then (
              let label = Cursor.take cursor in
              Cursor.expect cursor Lex.Equals;
              Some label)
            else None
          in
          let argument =
            if Cursor.kind cursor = Lex.Lambda then binding () else ([], hole ())
          in
          Cursor.expect cursor closing;
          (visibility, label, argument)
      | _ -> Cursor.fail cursor "expected an argument of the syntax declaration"
    in
    arguments :=
      { Concrete.syntax_visibility; syntax_label; syntax_binders; syntax_body }
      :: !arguments
  done;
  Cursor.expect cursor Lex.Equals;
  let notation = ref [] in
  while Cursor.kind cursor <> Lex.End && Cursor.kind cursor <> Lex.Semicolon do
    notation := Cursor.take cursor :: !notation
  done;
  if !notation = [] then Cursor.fail cursor "expected a notation";
  {
    Concrete.token = first;
    decl =
      Concrete.Syntax
        { name; arguments = List.rev !arguments; notation = List.rev !notation };
  }
