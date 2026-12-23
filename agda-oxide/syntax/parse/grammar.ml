type telescope_part =
  | Parameters of int * Concrete.binding list
  | Local_declarations of int * Concrete.declaration list

type parenthesized_declaration =
  | No_declaration
  | Telescope_declaration of int * Concrete.declaration list
  | Let_atom of Concrete.expr

include Grammar_tokens

type attributes = Binders.attributes = {
  irrelevant : bool;
  erasure : Concrete.erasure option;
  tactic : Concrete.expr option;
}

let at_typed_binding = Binding_lookahead.at_typed_binding

let rec expression cursor =
  Cursor.enter cursor;
  let result =
    match Cursor.kind cursor with
    | Lex.Lambda -> lambda cursor
    | Lex.Forall -> forall cursor
    | Lex.At -> annotated_arrow cursor
    | Lex.Keyword when Cursor.word cursor "let" -> let_in cursor
    | Lex.Keyword when Cursor.word cursor "do" -> do_block cursor
    | _ -> (
        if at_typed_binding cursor then
          let first = Cursor.token_at cursor cursor.position in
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

(* [@0 A → B] and [@irr A → B]. *)
and annotated_arrow cursor =
  let first = Cursor.token_at cursor cursor.position in
  let irrelevant, erasure = arrow_attributes cursor in
  let domain = application cursor in
  let domain =
    if irrelevant then Cursor.node cursor first (Concrete.Dot domain)
    else domain
  in
  Cursor.expect cursor Lex.Arrow;
  let codomain = expression cursor in
  Cursor.node cursor first
    (match erasure with
    | Some quantity -> Concrete.Erased_arrow (quantity, domain, codomain)
    | None -> Concrete.Arrow (domain, codomain))

and arrow_after cursor (left : Concrete.expr) =
  if Cursor.accept cursor Lex.Arrow then
    let right = expression cursor in
    Cursor.node cursor left.first (Concrete.Arrow (left, right))
  else left

and telescope cursor = Binders.telescope { atom; expression } cursor

(* Read the declarations once. An [in] continues an expression and a
   closing parenthesis continues the telescope outside it. *)
and parenthesized_declaration cursor =
  if starts_parenthesized cursor "open" then (
    let opening = Cursor.take cursor in
    let declaration = cursor.declaration cursor in
    Cursor.expect cursor Lex.Right_paren;
    match declaration.decl with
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
      Cursor.fail_at expression.first "expected a telescope binding"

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

and pi_with_locals (cursor : Cursor.cursor) first read_bindings count reversed =
  let depth = cursor.depth in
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

and attributes ~binder ~irrelevant cursor =
  Binders.attributes { atom; expression } cursor ~binder ~irrelevant

and binders ?lambda_patterns ?stop_at_let cursor =
  Binders.binders ?lambda_patterns ?stop_at_let { atom; expression } cursor

and forall cursor =
  let first = Cursor.take cursor in
  let quantified = binders ~stop_at_let:true ~lambda_patterns:false in
  let bindings = quantified cursor in
  pi_after cursor first quantified bindings

and lambda_clause cursor ~closing =
  Lambda.lambda_clause ~atom ~expression cursor ~closing

and lambda cursor =
  let where_clause cursor = lambda_clause cursor ~closing:Lex.End in
  let bindings cursor = binders ~lambda_patterns:true cursor in
  Lambda.lambda ~expression ~lambda_clause ~where_clause ~bindings cursor

and let_in cursor =
  let first = Cursor.take cursor in
  let declarations = Cursor.block cursor cursor.declaration in
  let_body cursor first declarations

and let_body cursor first declarations =
  if not (Cursor.accept_keyword cursor "in") then
    Cursor.fail cursor "expected in";
  let body = expression cursor in
  Cursor.node cursor first (Concrete.Let (declarations, body))

and do_block cursor =
  (* Each statement adds a continuation around the rest of the block. *)
  let statement (cursor : Cursor.cursor) =
    let statement = do_statement cursor in
    cursor.depth <- cursor.depth + 1;
    statement
  in
  Statements.do_block ~statement cursor

and do_statement cursor =
  Statements.do_statement ~let_body ~do_statement_after_let cursor

and do_statement_after_let cursor =
  let alternative cursor =
    Statements.alternative cursor (lambda_clause cursor ~closing:Lex.End)
  in
  Statements.do_statement_after_let ~do_bind ~alternative cursor

and do_bind cursor = Statements.do_bind ~expression cursor

and application cursor =
  if starts_tail cursor then expression cursor
  else if not (starts_atom cursor) then
    Cursor.fail cursor "expected an expression"
  else application_after cursor (atom cursor)

and application_after cursor (first : Concrete.expr) =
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
    Cursor.node cursor first.first (Concrete.Raw_app (List.rev !atoms))

and atom cursor =
  Cursor.enter cursor;
  let first = Cursor.token_at cursor cursor.position in
  let single form =
    ignore (Cursor.take cursor);
    Cursor.node cursor first form
  in
  let result =
    match Cursor.kind cursor with
    | Lex.Name when Cursor.matches cursor cursor.position "⦇⦈" ->
        single (Concrete.Idiom [])
    | Lex.Name when Cursor.matches cursor cursor.position "⦇" ->
        Atom_forms.idiom ~application cursor first ~ascii:false
    (* Agda reserves […] as the spelling of [...]. *)
    | Lex.Name when Cursor.matches cursor cursor.position "…" ->
        single Concrete.Ellipsis
    | Lex.Name -> Atom_forms.name_or_alias ~atom cursor first
    | Lex.Underscore -> single Concrete.Underscore
    | Lex.Hole -> single Concrete.Question
    | Lex.Exponent -> single Concrete.Float
    | Lex.Decimal | Lex.Natural | Lex.Negative | Lex.String | Lex.Character ->
        Atom_forms.literal cursor first
    | Lex.Left_paren when starts_ascii_idiom cursor ->
        Atom_forms.idiom ~application cursor first ~ascii:true
    | Lex.Left_paren -> Atom_forms.parenthesized ~expression cursor first
    | Lex.Left_brace | Lex.Left_instance ->
        Atom_forms.hidden_argument ~expression cursor first
    | Lex.Dot -> Atom_forms.dotted ~atom cursor first
    | Lex.Markup_open -> Markup.html ~expression cursor first
    | Lex.Keyword when Cursor.word cursor "record" ->
        Atom_forms.record ~atom ~expression ~module_arguments cursor first
    | Lex.Keyword when reflection_keyword cursor -> single Concrete.Quote
    | _ -> Cursor.fail cursor "expected an expression"
  in
  Cursor.leave cursor;
  result

and module_arguments cursor = List.rev (reversed_module_arguments cursor)

and reversed_module_arguments ?(import = false) cursor =
  let arguments = ref [] in
  while starts_atom cursor && not (import && ends_with_alias cursor) do
    arguments := atom cursor :: !arguments
  done;
  !arguments

(* Avoid building two transient expression nodes when a simple alias
   ends the declaration. Other suffixes are classified after parsing. *)
and ends_with_alias (cursor : Cursor.cursor) =
  Cursor.word cursor "as"
  &&
  let target = cursor.position + 1 in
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
