include Concrete

let split_inversion cursor written ~missing =
  let arrow (expr : expr) =
    expr.first = expr.last
    && (Lex.matches cursor.Cursor.tokens expr.first "←"
       || Lex.matches cursor.tokens expr.first "<-")
  in
  match written.form with
  | Raw_app atoms when List.exists arrow atoms ->
      let rec split before = function
        | separator :: after when arrow separator ->
            let application last = function
              | [ expression ] -> expression
              | first :: _ as atoms ->
                  Cursor.spend cursor;
                  { first = first.first; last; form = Raw_app atoms }
              | [] -> Cursor.fail_at separator.first missing
            in
            let last =
              match before with [] -> separator.first | last :: _ -> last.last
            in
            let pattern = application last (List.rev before) in
            (application written.last after, Some (pattern, separator.first))
        | atom :: rest -> split (atom :: before) rest
        | [] -> raise (Invalid_argument "inversion separator")
      in
      split [] atoms
  | _ when arrow written -> Cursor.fail_at written.first missing
  | _ -> (written, None)

(* [x y : A], [.x : A], [{x} : A], and [{{x}} : A]: the names a signature
   declares. A dotted name declares an irrelevant field or definition. Braces
   declare hidden and instance fields. *)
let signature cursor first lhs ~erasure ~tactic =
  let irrelevant = ref false in
  let visibility = ref Explicit in
  let rec declared (atom : expr) =
    match atom.form with
    | Ident when atom.first = atom.last -> [ atom.first ]
    | Underscore -> [ atom.first ]
    | Dot ({ form = Ident | Braces _ | Double_braces _; _ } as inner) ->
        irrelevant := true;
        declared inner
    | Braces inner ->
        visibility := Implicit;
        all_declared inner
    | Double_braces inner ->
        visibility := Instance;
        all_declared inner
    | _ -> Cursor.fail_at atom.first "expected a declared name"
  and all_declared (expr : expr) =
    match expr.form with
    | Raw_app atoms -> List.concat_map declared atoms
    | _ -> declared expr
  in
  let names = all_declared lhs in
  let type_ = Grammar.expression cursor in
  {
    token = first;
    decl =
      Signature
        {
          names;
          type_;
          irrelevant = !irrelevant;
          visibility = !visibility;
          erasure;
          tactic;
        };
  }

(* [rewrite p | q] and [rewrite p rewrite q] rewrite with [p], then with [q]. *)
let rewrites cursor =
  let rewrites = ref [] in
  while Cursor.accept_keyword cursor "rewrite" do
    rewrites := Grammar.expression cursor :: !rewrites;
    while Cursor.accept cursor Lex.Bar do
      rewrites := Grammar.expression cursor :: !rewrites
    done
  done;
  List.rev !rewrites

(* [using p ← e | q ← f]: patterns matched against values before the
   right-hand side. *)
let using_bindings cursor =
  let using_ = ref [] in
  let using_binding () =
    let written = Grammar.expression cursor in
    let value, pattern =
      split_inversion cursor written
        ~missing:"a using binding needs a pattern and an expression"
    in
    match pattern with
    | Some (pattern, _) -> using_ := (pattern, value) :: !using_
    | None -> Cursor.fail_at written.first "a using binding needs a left arrow"
  in
  while Cursor.accept_keyword cursor "using" do
    using_binding ();
    while Cursor.accept cursor Lex.Bar do
      using_binding ()
    done
  done;
  List.rev !using_

(* [with e | p ← f in eq] groups. Inline items, written with an inversion
   pattern, come before ordinary ones and may end with [rewrite]. Each further
   [with] after only inline items enters one more nesting level; the caller
   restores the depth after the clause. *)
let withs cursor =
  let withs = ref [] in
  let ordinary = ref false in
  while Cursor.keyword cursor "with" do
    if !withs <> [] && not !ordinary then Cursor.enter cursor;
    ignore (Cursor.take cursor);
    let with_expression ~starts_group =
      let written = Grammar.expression cursor in
      let expression, inversion =
        split_inversion cursor written
          ~missing:"an inline with needs a pattern and an expression"
      in
      let binder =
        if Cursor.accept_keyword cursor "in" then Some (Cursor.name cursor)
        else None
      in
      (match inversion with
      | Some (_, arrow) when !ordinary ->
          Cursor.fail_at arrow
            "an inline with item cannot follow an ordinary one"
      | None -> ordinary := true
      | Some _ -> ());
      { expression; binder; inversion; starts_group; rewrites_after = [] }
    in
    withs := with_expression ~starts_group:(!withs <> []) :: !withs;
    while Cursor.accept cursor Lex.Bar do
      withs := with_expression ~starts_group:false :: !withs
    done;
    if (not !ordinary) && Cursor.keyword cursor "rewrite" then
      match !withs with
      | final :: preceding ->
          withs := { final with rewrites_after = rewrites cursor } :: preceding
      | [] -> Cursor.fail cursor "expected an inline with item before rewrite"
  done;
  List.rev !withs

let module_name cursor =
  if Cursor.kind cursor = Lex.Name then Grammar.qualified_name cursor
  else Cursor.fail cursor "expected a module name"

(* [M e using (x)] after an [open]. *)
let opened_module cursor first =
  let name = module_name cursor in
  let arguments = Grammar.module_arguments cursor in
  let directive = Directives.directive cursor in
  { token = first; decl = Open { name; arguments; directive } }

(* [unfolding x y] at the start of an [opaque] block. *)
let unfolding cursor first =
  ignore (Cursor.take cursor);
  let names = ref [] in
  while Cursor.kind cursor = Lex.Name do
    names := Grammar.qualified_name cursor :: !names
  done;
  if !names = [] then Cursor.fail cursor "expected a name to unfold";
  { token = first; decl = Unfolding (List.rev !names) }

(* [unquoteDecl x y = e], [unquoteDef x = e], or
   [unquoteDecl data D constructor c₁ c₂ = e]. *)
let unquote cursor first =
  let definition = Cursor.word cursor "unquoteDef" in
  ignore (Cursor.take cursor);
  let data = (not definition) && Cursor.keyword cursor "data" in
  if data then ignore (Cursor.take cursor);
  let names = ref [] in
  let read () =
    while Cursor.kind cursor = Lex.Name do
      names := Cursor.take cursor :: !names
    done
  in
  if data then (
    if Cursor.kind cursor <> Lex.Name then
      Cursor.fail cursor "expected a datatype name";
    names := [ Cursor.take cursor ];
    if Cursor.keyword cursor "constructor" then (
      ignore (Cursor.take cursor);
      read ()))
  else read ();
  if !names = [] then Cursor.fail cursor "expected a name to define";
  Cursor.expect cursor Lex.Equals;
  let value = Grammar.expression cursor in
  let kind =
    if definition then Unquote_def
    else if data then Unquote_data
    else Unquote_decl
  in
  { token = first; decl = Unquote { kind; names = List.rev !names; value } }

(* [pattern p x {y} = e], or a lone [pattern] record directive at the end of
   a record. *)
let pattern_synonym cursor first =
  ignore (Cursor.take cursor);
  if Cursor.kind cursor = Lex.End then
    { token = first; decl = Record_directive first }
  else
    let name = Cursor.name cursor in
    let parameters = ref [] in
    let running = ref true in
    while !running do
      match Cursor.kind cursor with
      | Lex.Name -> parameters := (Cursor.take cursor, Explicit) :: !parameters
      | Lex.Left_brace | Lex.Left_instance ->
          let visibility = Grammar.hidden_open cursor in
          if Cursor.kind cursor <> Lex.Name then
            Cursor.fail cursor "expected the name of a parameter";
          let parameter = Cursor.take cursor in
          (* A hidden parameter can repeat its own name as a label.
             A pattern synonym cannot rename that parameter. *)
          let parameter =
            if visibility = Implicit && Cursor.accept cursor Lex.Equals then (
              if Cursor.kind cursor <> Lex.Name then
                Cursor.fail cursor "expected the name of a parameter";
              if
                not
                  (Cursor.word cursor (Lex.text cursor.Cursor.tokens parameter))
              then
                Cursor.fail cursor
                  "a pattern synonym parameter cannot be renamed";
              Cursor.take cursor)
            else parameter
          in
          Grammar.close_group cursor visibility;
          parameters := (parameter, visibility) :: !parameters
      | _ -> running := false
    done;
    Cursor.expect cursor Lex.Equals;
    let body = Grammar.expression cursor in
    {
      token = first;
      decl = Pattern_synonym { name; parameters = List.rev !parameters; body };
    }

(* [syntax f x (λ y → B) = notation]: the notation of [f], with holes for
   its arguments and binders over them. *)
let syntax cursor first =
  ignore (Cursor.take cursor);
  let name = Cursor.name cursor in
  (* Agda: a syntax declaration is for a name with one name part. *)
  if String.contains (Lex.text cursor.Cursor.tokens name) '_' then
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
      | Lex.Name | Lex.Underscore -> (Explicit, None, ([], Cursor.take cursor))
      | Lex.Left_paren ->
          ignore (Cursor.take cursor);
          let argument = binding () in
          Cursor.expect cursor Lex.Right_paren;
          (Explicit, None, argument)
      | (Lex.Left_brace | Lex.Left_instance) as opening ->
          (* In syntax declarations Agda uses single-token instance
             delimiters. A label names the parameter, not a hole. *)
          let visibility, closing =
            if opening = Lex.Left_brace then (Implicit, Lex.Right_brace)
            else (Instance, Lex.Right_instance)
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
      { syntax_visibility; syntax_label; syntax_binders; syntax_body }
      :: !arguments
  done;
  Cursor.expect cursor Lex.Equals;
  let notation = ref [] in
  while Cursor.kind cursor <> Lex.End && Cursor.kind cursor <> Lex.Semicolon do
    notation := Cursor.take cursor :: !notation
  done;
  if !notation = [] then Cursor.fail cursor "expected a notation";
  {
    token = first;
    decl =
      Syntax
        { name; arguments = List.rev !arguments; notation = List.rev !notation };
  }

(* A telescope entry in force for the remaining parameters and the body. *)
let local_entry declaration =
  {
    visibility = Explicit;
    names = [];
    type_ = None;
    irrelevant = false;
    erasure = None;
    tactic = None;
    pattern = None;
    local = Some declaration;
  }

(* A declaration ends at the end of its layout item, at a separator, at a
   closing bracket, or before [in]. *)
let ends_declaration cursor =
  Cursor.kind cursor = Lex.End
  || Cursor.kind cursor = Lex.Semicolon
  || Cursor.raw_kind cursor cursor.Cursor.position = Lex.Right_brace
  || Cursor.raw_kind cursor cursor.position = Lex.Right_instance
  || Cursor.raw_kind cursor cursor.position = Lex.Right_paren
  || Cursor.matches cursor cursor.position "in"

(* The telescope of a module can interleave openings and let blocks
   with its parameters. *)
let rec module_telescope cursor =
  let params = ref (Grammar.parameters cursor) in
  let continue_after local =
    params := !params @ [ local_entry local ] @ Grammar.parameters cursor
  in
  let running = ref true in
  while !running do
    if
      Cursor.kind cursor = Lex.Left_paren
      && Cursor.matches cursor (cursor.Cursor.position + 1) "open"
    then (
      ignore (Cursor.take cursor);
      let opened = opened_module cursor (Cursor.take cursor) in
      Cursor.expect cursor Lex.Right_paren;
      continue_after (Local_open opened))
    else if Grammar.starts_parenthesized cursor "let" then (
      ignore (Cursor.take cursor);
      let token = Cursor.take cursor in
      let declarations = Cursor.block cursor declaration in
      if declarations = [] then Cursor.fail cursor "expected a let declaration";
      Cursor.expect cursor Lex.Right_paren;
      continue_after (Local_let (token, declarations)))
    else running := false
  done;
  !params

(* [data D ps : A where cs] or [record R ps : A where fs] after its keyword:
   the name, parameters, signature, and members. A declaration needs a
   signature, members, or both. *)
and type_declaration cursor ~kind =
  ignore (Cursor.take cursor);
  let erasure = Grammar.optional_erasure cursor in
  let name = Cursor.name cursor in
  let params = Grammar.parameters cursor in
  let signature =
    if Cursor.accept cursor Lex.Colon then Some (Grammar.expression cursor)
    else None
  in
  if erasure <> None && signature = None then
    Cursor.fail cursor "a quantity belongs on the type signature";
  let members =
    if Cursor.accept_keyword cursor "where" then
      Some (Cursor.block cursor declaration)
    else None
  in
  if signature = None && members = None then
    Cursor.fail cursor ("expected a " ^ kind ^ " signature or definition");
  (erasure, name, params, signature, members)

and data cursor first =
  let erasure, name, params, signature, constructors =
    type_declaration cursor ~kind:"datatype"
  in
  {
    token = first;
    decl = Data { erasure; name; params; signature; constructors };
  }

and record cursor first =
  let erasure, name, params, signature, body =
    type_declaration cursor ~kind:"record"
  in
  { token = first; decl = Record { erasure; name; params; signature; body } }

and module_ cursor first ~opened =
  ignore (Cursor.take cursor);
  let erasure = Grammar.optional_erasure cursor in
  let name =
    match Cursor.kind cursor with
    | Lex.Underscore ->
        ignore (Cursor.take cursor);
        None
    | Lex.Name -> Some (Grammar.qualified_name cursor)
    | _ -> Cursor.fail cursor "expected a module name"
  in
  let params = module_telescope cursor in
  if Cursor.accept cursor Lex.Equals then
    let name =
      match name with
      | Some name when name.first = name.last -> name.first
      | _ -> Cursor.fail cursor "a module alias needs an unqualified name"
    in
    let target = Grammar.application cursor in
    let directive = Directives.directive cursor in
    {
      token = first;
      decl = Module_alias { erasure; opened; name; params; target; directive };
    }
  else (
    if opened then Cursor.fail cursor "expected a module application";
    if not (Cursor.accept_keyword cursor "where") then
      Cursor.fail cursor "expected module where";
    let body = Cursor.block cursor declaration in
    { token = first; decl = Module { erasure; name; params; body } })

and fixity cursor first associativity =
  ignore (Cursor.take cursor);
  let level = Cursor.fixity_level cursor first in
  let names = ref [] in
  while Cursor.kind cursor = Lex.Name do
    names := Cursor.take cursor :: !names
  done;
  if !names = [] then Cursor.fail cursor "expected an operator name";
  {
    token = first;
    decl = Fixity { associativity; level; names = List.rev !names };
  }

and clause_or_signature ?(erasure = None) ?(tactic = None) cursor first =
  let lhs = Grammar.application cursor in
  if Cursor.accept cursor Lex.Colon then
    signature cursor first lhs ~erasure ~tactic
  else (
    Option.iter
      (fun annotation ->
        Cursor.fail_at annotation.at "unsupported syntax: erasure on a clause")
      erasure;
    Option.iter
      (fun (tactic : expr) ->
        Cursor.fail_at tactic.first "unsupported syntax: a tactic on a clause")
      tactic;
    clause cursor first lhs)

and clause cursor first lhs =
  let with_patterns = ref [] in
  while Cursor.accept cursor Lex.Bar do
    with_patterns := Grammar.application cursor :: !with_patterns
  done;
  let rewrites = rewrites cursor in
  let using_ = using_bindings cursor in
  let depth = cursor.Cursor.depth in
  let withs = withs cursor in
  let rhs =
    if Cursor.accept cursor Lex.Equals then Some (Grammar.expression cursor)
    else None
  in
  let where_ = where_block cursor in
  cursor.depth <- depth;
  {
    token = first;
    decl =
      Clause
        {
          catchall = None;
          lhs;
          with_patterns = List.rev !with_patterns;
          rewrites;
          using_;
          withs;
          rhs;
          where_;
        };
  }

and where_block cursor =
  if Cursor.accept_keyword cursor "where" then
    let declarations =
      if
        Cursor.keyword cursor "instance"
        && not (Cursor.begins_line cursor cursor.Cursor.position)
      then
        (* The instance declarations establish the layout after an inline
           keyword, which can be farther right than its contents. *)
        [ declaration cursor ]
      else Cursor.block cursor declaration
    in
    Some (Local_where declarations)
  else if Cursor.keyword cursor "module" then (
    let module_token = Cursor.take cursor in
    let module_name =
      if Cursor.accept cursor Lex.Underscore then None
      else Some (Cursor.name cursor)
    in
    if not (Cursor.accept_keyword cursor "where") then
      Cursor.fail cursor "expected module where";
    let body = Cursor.block cursor declaration in
    Some (Named_where { module_name; module_token; body }))
  else None

and declaration cursor = declaration_in ~interleaved:false cursor

and declaration_in ~interleaved cursor =
  Cursor.enter cursor;
  Cursor.spend cursor;
  let first = Cursor.token_at cursor cursor.Cursor.position in
  let result =
    match Cursor.kind cursor with
    | Lex.Pragma ->
        cursor.has_imports_or_pragmas <- true;
        ignore (Cursor.take cursor);
        { token = first; decl = Pragma }
    | Lex.At ->
        let erasure, tactic = Grammar.attributes cursor in
        clause_or_signature ~erasure ~tactic cursor first
    | Lex.Keyword -> keyword_declaration ~interleaved cursor first
    | Lex.End -> Cursor.fail cursor "expected a declaration"
    | _ -> clause_or_signature cursor first
  in
  if not (ends_declaration cursor) then
    Cursor.fail cursor "unexpected token after a declaration";
  Cursor.leave cursor;
  result

(* A declaration introduced by its keyword. *)
and keyword_declaration ~interleaved cursor first =
  let block_of kind =
    ignore (Cursor.take cursor);
    { token = first; decl = Block (kind, Cursor.block cursor declaration) }
  in
  if
    interleaved && Cursor.word cursor "data"
    && Cursor.raw_kind cursor (cursor.Cursor.position + 1) = Lex.Underscore
  then interleaved_constructors cursor first
  else if Cursor.word cursor "data" then data cursor first
  else if Cursor.word cursor "record" then
    if Cursor.raw_kind cursor (cursor.position + 1) = Lex.Left_brace then
      clause_or_signature cursor first
    else record cursor first
  else if Cursor.word cursor "module" then module_ cursor first ~opened:false
  else if Cursor.word cursor "open" then (
    ignore (Cursor.take cursor);
    if Cursor.keyword cursor "import" then import cursor first ~opened:true
    else if Cursor.keyword cursor "module" then
      module_ cursor first ~opened:true
    else opened_module cursor first)
  else if Cursor.word cursor "import" then import cursor first ~opened:false
  else if Cursor.word cursor "infix" then fixity cursor first Non
  else if Cursor.word cursor "infixl" then fixity cursor first Left
  else if Cursor.word cursor "infixr" then fixity cursor first Right
  else if Cursor.word cursor "postulate" then block_of Postulate
  else if Cursor.word cursor "primitive" then block_of Primitive
  else if Cursor.word cursor "private" then block_of Private
  else if Cursor.word cursor "abstract" then block_of Abstract
  else if Cursor.word cursor "instance" then block_of Instance_block
  else if Cursor.word cursor "mutual" then block_of Mutual
  else if Cursor.word cursor "interleaved" then (
    ignore (Cursor.take cursor);
    Cursor.expect_word cursor "mutual";
    let inner = Cursor.block cursor (declaration_in ~interleaved:true) in
    { token = first; decl = Block (Interleaved, inner) })
  else if Cursor.word cursor "variable" then block_of Variable
  else if Cursor.word cursor "field" then block_of Field
  else if Cursor.word cursor "opaque" then block_of Opaque
  else if Cursor.word cursor "macro" then block_of Macro
  else if Cursor.word cursor "overlap" then block_of Overlap
  else if Cursor.word cursor "unfolding" then unfolding cursor first
  else if Cursor.word cursor "unquoteDecl" || Cursor.word cursor "unquoteDef"
  then unquote cursor first
  else if Cursor.word cursor "constructor" then (
    ignore (Cursor.take cursor);
    { token = first; decl = Record_constructor (Cursor.name cursor) })
  else if
    Cursor.word cursor "inductive"
    || Cursor.word cursor "coinductive"
    || Cursor.word cursor "eta-equality"
    || Cursor.word cursor "no-eta-equality"
  then { token = first; decl = Record_directive (Cursor.take cursor) }
  else if Cursor.word cursor "pattern" then pattern_synonym cursor first
  else if Cursor.word cursor "syntax" then syntax cursor first
  else Cursor.unsupported cursor ("declaration " ^ Lex.text cursor.tokens first)

(* [data _ where cs] inside [interleaved mutual]: constructors of a datatype
   whose signature came earlier. *)
and interleaved_constructors cursor first =
  ignore (Cursor.take cursor);
  let name = Cursor.take cursor in
  Cursor.expect_word cursor "where";
  let constructors = Some (Cursor.block cursor declaration) in
  {
    token = first;
    decl =
      Data { erasure = None; name; params = []; signature = None; constructors };
  }

and import cursor first ~opened =
  cursor.Cursor.has_imports_or_pragmas <- true;
  let import_keyword = Cursor.take cursor in
  let name = module_name cursor in
  (* Only imports interpret a final pair of atoms [as M] as an alias.
     Earlier occurrences and a trailing [as] are ordinary arguments. *)
  let arguments, has_as, alias =
    match Grammar.reversed_module_arguments ~import:true cursor with
    | args when Cursor.word cursor "as" ->
        ignore (Cursor.take cursor);
        let target = Cursor.take cursor in
        let alias =
          if Lex.kind cursor.tokens target = Lex.Underscore then None
          else Some target
        in
        (List.rev args, true, alias)
    | target :: { form = Ident; first; last } :: rest
      when first = last && Lex.matches cursor.tokens first "as" ->
        let alias =
          match target.form with
          | Ident when target.first = target.last -> Some target.first
          | Underscore -> None
          | _ -> Cursor.fail_at target.first "expected a module alias"
        in
        (List.rev rest, true, alias)
    | args -> (List.rev args, false, None)
  in
  let directive = Directives.directive cursor in
  (* Agda desugars application to an import starting at [import]. The
     range of an unapplied import with [as] starts at the module name. *)
  let import_start =
    if arguments <> [] then import_keyword
    else if has_as then name.first
    else first
  in
  {
    token = first;
    decl = Import { import_start; opened; name; arguments; alias; directive };
  }

(* Whether the top-level module header starts here: [module] followed by
   [where] outside any brackets, before an [=] or the end of input. *)
let header_follows cursor =
  Cursor.raw_kind cursor cursor.Cursor.position = Lex.Keyword
  && Cursor.matches cursor cursor.position "module"
  &&
  let position = ref (cursor.position + 1) in
  let depth = ref 0 in
  let result = ref None in
  while !result = None do
    (match Cursor.raw_kind cursor !position with
    | Lex.End -> result := Some false
    | Lex.Equals when !depth = 0 -> result := Some false
    | Lex.Left_paren | Lex.Left_brace -> incr depth
    | Lex.Right_paren | Lex.Right_brace -> decr depth
    | Lex.Left_instance -> depth := !depth + 2
    | Lex.Right_instance -> depth := !depth - 2
    | Lex.Keyword when !depth = 0 && Cursor.matches cursor !position "where" ->
        result := Some true
    | _ -> ());
    incr position
  done;
  !result = Some true

(* The option pragmas and imports that may precede the top-level module
   header, in source order. Each is read at its own column. *)
let leading_declarations cursor =
  let leading = ref [] in
  let running = ref true in
  while !running do
    if cursor.Cursor.position >= cursor.count || header_follows cursor then
      running := false
    else
      let leads =
        match Cursor.raw_kind cursor cursor.position with
        | Lex.Pragma -> true
        | Lex.Keyword ->
            Cursor.matches cursor cursor.position "open"
            || Cursor.matches cursor cursor.position "import"
        | _ -> false
      in
      if leads then (
        cursor.indent <- Cursor.column_at cursor cursor.position;
        cursor.item <- cursor.position;
        leading := declaration cursor :: !leading;
        cursor.indent <- 0;
        cursor.item <- -1)
      else running := false
  done;
  List.rev !leading

(* The parsed file, with the facts the cursor gathered while parsing it. *)
let file cursor ~preamble ~header declarations =
  {
    tokens = cursor.Cursor.tokens;
    preamble;
    header;
    declarations;
    has_imports_or_pragmas = cursor.has_imports_or_pragmas;
    first_erasure = cursor.first_erasure;
    ignored_attributes = List.rev cursor.ignored_attributes;
  }

(* [module M ps where ds] after the leading declarations. *)
let headed_file cursor ~preamble =
  cursor.Cursor.item <- cursor.Cursor.position;
  ignore (Cursor.take cursor);
  let name =
    match Cursor.raw_kind cursor cursor.position with
    | Lex.Name -> Grammar.qualified_name cursor
    | Lex.Underscore ->
        let first = Cursor.take cursor in
        { first; last = first; form = Underscore }
    | _ -> Cursor.fail cursor "expected a module name"
  in
  cursor.item <- -1;
  cursor.indent <- 0;
  let params = module_telescope cursor in
  Cursor.expect_word cursor "where";
  let body = Cursor.block cursor declaration in
  file cursor ~preamble ~header:(Some (name, params)) body

(* Without a header, the leading declarations start the top-level body. *)
let headerless_file cursor ~leading =
  let body =
    if cursor.Cursor.position < cursor.count then
      Cursor.block cursor declaration
    else []
  in
  file cursor ~preamble:[] ~header:None (leading @ body)

let parse ?max_depth ?max_nodes tokens =
  if Lex.has_errors tokens then
    raise (Error { token = 0; message = "source contains lexical errors" });
  let cursor = Cursor.cursor_of ?max_depth ?max_nodes tokens in
  cursor.Cursor.declaration <- declaration;
  let leading = leading_declarations cursor in
  let file =
    if cursor.position < cursor.count && header_follows cursor then
      headed_file cursor ~preamble:leading
    else headerless_file cursor ~leading
  in
  if cursor.position < cursor.count then
    Cursor.fail cursor "unexpected token after the module";
  file
