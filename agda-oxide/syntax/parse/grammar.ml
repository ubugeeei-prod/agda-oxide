type telescope_part =
  | Parameters of int * Concrete.binding list
  | Local_declarations of int * Concrete.declaration list

type parenthesized_declaration =
  | No_declaration
  | Telescope_declaration of int * Concrete.declaration list
  | Let_atom of Concrete.expr

include Grammar_tokens

let rec expression cursor =
  Cursor.enter cursor;
  let result =
    match Cursor.kind cursor with
    | Lex.Lambda -> lambda cursor
    | Lex.Forall -> forall cursor
    | Lex.At ->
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

and arrow_after cursor (left : Concrete.expr) =
  if Cursor.accept cursor Lex.Arrow then
    let right = expression cursor in
    Cursor.node cursor left.first (Concrete.Arrow (left, right))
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
  let irrelevant, erasure, tactic =
    attributes ~binder:true ~irrelevant cursor
  in
  if
    visibility <> Concrete.Explicit
    && Cursor.kind cursor = Lex.Name
    && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Equals
  then (
    let binding : Concrete.binding = named_binding cursor visibility in
    close_group cursor visibility;
    { binding with irrelevant; erasure; tactic } :: reversed)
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
    | Lex.Name when Cursor.raw_kind cursor (cursor.position + 1) = Lex.At ->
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
  let prepend reversed (visibility, names, pattern) : Concrete.binding list =
    {
      visibility;
      names;
      type_;
      irrelevant;
      erasure;
      tactic;
      pattern;
      local = None;
    }
    :: reversed
  in
  match groups with
  | [ group ] -> prepend reversed group
  | _ -> List.fold_left prepend reversed (List.rev groups)

(* Binder relevance is independent of erasure and tactic attributes.
   Declarations retain their own attribute grammar. *)
and attributes ~binder ~irrelevant cursor =
  let seen = ref irrelevant and irrelevant = ref irrelevant in
  let erasure = ref None and tactic = ref None in
  while Cursor.kind cursor = Lex.At do
    if
      Cursor.raw_kind cursor (cursor.position + 1) = Lex.Left_paren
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
    else if binder && relevance_attribute cursor then (
      let marked = take_relevance cursor ~seen:!seen in
      seen := true;
      irrelevant := !irrelevant || marked)
    else if binder && Option.is_some !erasure then
      Cursor.fail cursor "conflicting erasure annotations"
    else erasure := Some (erased ~binder cursor)
  done;
  (!irrelevant, !erasure, !tactic)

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
             && Cursor.raw_kind cursor (cursor.position + 1) = Lex.At
             && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Left_paren ->
          (* [λ p@(a , b) → …] names the argument and takes it apart. *)
          bindings := as_pattern_binding cursor None :: !bindings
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
            free_group ~lambda_patterns cursor Concrete.Explicit
              ~irrelevant:false !bindings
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

and free_binding cursor visibility ~irrelevant erasure : Concrete.binding =
  {
    visibility;
    names = [ binder_name cursor ];
    type_ = None;
    irrelevant;
    erasure;
    tactic = None;
    pattern = None;
    local = None;
  }

(* A lambda binder that takes its argument apart: [λ (a , b) → …]. *)
and pattern_binding cursor visibility : Concrete.binding =
  let pattern = atom cursor in
  {
    visibility;
    names = [];
    type_ = None;
    irrelevant = false;
    erasure = None;
    tactic = None;
    pattern = Some pattern;
    local = None;
  }

and as_pattern_binding cursor erasure =
  let name = Cursor.take cursor in
  ignore (Cursor.take cursor);
  let binding = pattern_binding cursor Concrete.Explicit in
  { binding with names = [ name ]; erasure }

and named_binding cursor visibility : Concrete.binding =
  let argument = Cursor.take cursor in
  ignore (Cursor.take cursor);
  let name = binder_name cursor in
  let form =
    if Lex.kind cursor.tokens name = Lex.Underscore then Concrete.Underscore
    else Concrete.Ident
  in
  Cursor.spend cursor;
  Cursor.spend cursor;
  let inner : Concrete.expr = { first = name; last = name; form } in
  (* [λ {A = X : T} → …] also gives the binder's type. *)
  let type_ =
    if Cursor.accept cursor Lex.Colon then Some (expression cursor) else None
  in
  {
    visibility;
    names = [ name ];
    type_;
    irrelevant = false;
    erasure = None;
    tactic = None;
    (* The argument's name and the binder, for the checker to match. *)
    pattern =
      Some
        {
          first = argument;
          last = name;
          form = Concrete.Named (argument, inner);
        };
    local = None;
  }

and free_group ?(lambda_patterns = false) cursor visibility ~irrelevant bindings
    =
  let irrelevant, erasure, tactic =
    attributes ~binder:true ~irrelevant cursor
  in
  let unrestricted =
    match erasure with
    | Some { quantity = Concrete.Omega; _ } -> visibility = Concrete.Explicit
    | _ -> false
  in
  let patterns =
    lambda_patterns && (not irrelevant)
    &&
    if visibility = Concrete.Explicit then unrestricted && tactic = None
    else erasure = None
  in
  let rec read bindings =
    if closes_group cursor visibility then bindings
    else if patterns && Cursor.kind cursor = Lex.Left_paren then
      read ({ (pattern_binding cursor visibility) with erasure } :: bindings)
    else if
      patterns && unrestricted
      && Cursor.kind cursor = Lex.Name
      && Cursor.raw_kind cursor (cursor.position + 1) = Lex.At
      && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Left_paren
    then read (as_pattern_binding cursor erasure :: bindings)
    else if
      (not irrelevant) && erasure = None && tactic = None
      && visibility <> Concrete.Explicit
      && Cursor.kind cursor = Lex.Name
      && Cursor.raw_kind cursor (cursor.position + 1) = Lex.Equals
    then
      (* [λ {A = X} → …] binds the hidden argument named [A] as [X]; it
         stands alone in its braces. *)
      named_binding cursor visibility :: bindings
    else
      read
        ({ (free_binding cursor visibility ~irrelevant erasure) with tactic }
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

and extended_lambda_follows cursor = Lambda.extended_lambda_follows cursor

and lambda_clause cursor ~closing =
  Lambda.lambda_clause ~atom ~expression cursor ~closing

and lambda cursor =
  let where_clause cursor = lambda_clause cursor ~closing:Lex.End in
  let bindings cursor = binders ~lambda_patterns:true cursor in
  Lambda.lambda ~expression ~lambda_clause ~where_clause ~bindings cursor

and absurd_lambda_visibility cursor = Lambda.absurd_lambda_visibility cursor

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
  let result =
    match Cursor.kind cursor with
    | Lex.Name when Cursor.matches cursor cursor.position "⦇⦈" ->
        ignore (Cursor.take cursor);
        Cursor.node cursor first (Concrete.Idiom [])
    | Lex.Name when Cursor.matches cursor cursor.position "⦇" ->
        ignore (Cursor.take cursor);
        idiom_branches cursor first ~ascii:false
    | Lex.Name when Cursor.matches cursor cursor.position "…" ->
        (* Agda reserves […] as the spelling of [...]. *)
        ignore (Cursor.take cursor);
        Cursor.node cursor first Concrete.Ellipsis
    | Lex.Name ->
        let name = qualified_name cursor in
        if Cursor.kind cursor = Lex.At && name.first = name.last then (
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
        let inner : Concrete.expr =
          if closes_group cursor visibility then
            { first; last = first; form = Concrete.Absurd }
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

and html cursor first = Markup.html ~expression cursor first
and markup_node cursor first node = Markup.markup_node cursor first node
and markup_children cursor = Markup.markup_children ~expression cursor
and markup_element cursor = Markup.markup_element ~expression cursor

and markup_fragment cursor first =
  Markup.markup_fragment ~expression cursor first

and braced_markup cursor = Markup.braced_markup ~expression cursor
and literal cursor first = Atom_forms.literal cursor first

and parenthesized cursor first =
  Atom_forms.parenthesized ~expression cursor first

and dotted cursor first = Atom_forms.dotted ~atom cursor first

and idiom_branches cursor first ~ascii =
  let closes = if ascii then closes_ascii_idiom else closes_idiom in
  let expected =
    if ascii then "expected |) to close the idiom bracket"
    else "expected ⦈ to close the idiom bracket"
  in
  let rec needs_parens (expression : Concrete.expr) =
    match expression.form with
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
      && Cursor.raw_kind cursor (cursor.position + 1) <> Lex.Right_paren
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
  Atom_forms.record ~atom ~expression ~module_arguments cursor first

and braced cursor = Atom_forms.braced ~expression cursor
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
