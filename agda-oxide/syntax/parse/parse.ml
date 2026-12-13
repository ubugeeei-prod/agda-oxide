include Concrete
open Cursor
open Grammar
open Directives

let split_inversion cursor written ~missing =
  let arrow (expr : expr) =
    expr.first = expr.last
    && (Lex.matches cursor.tokens expr.first "←"
       || Lex.matches cursor.tokens expr.first "<-")
  in
  match written.form with
  | Raw_app atoms when List.exists arrow atoms ->
      let rec split before = function
        | separator :: after when arrow separator ->
            let application last = function
              | [ expression ] -> expression
              | first :: _ as atoms ->
                  spend cursor;
                  { first = first.first; last; form = Raw_app atoms }
              | [] -> fail_at separator.first missing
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
  | _ when arrow written -> fail_at written.first missing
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
    | _ -> fail_at atom.first "expected a declared name"
  and all_declared (expr : expr) =
    match expr.form with
    | Raw_app atoms -> List.concat_map declared atoms
    | _ -> declared expr
  in
  let names = all_declared lhs in
  let type_ = expression cursor in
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
  while accept_keyword cursor "rewrite" do
    rewrites := expression cursor :: !rewrites;
    while accept cursor Lex.Bar do
      rewrites := expression cursor :: !rewrites
    done
  done;
  List.rev !rewrites

(* [using p ← e | q ← f]: patterns matched against values before the
   right-hand side. *)
let using_bindings cursor =
  let using_ = ref [] in
  let using_binding () =
    let written = expression cursor in
    let value, pattern =
      split_inversion cursor written
        ~missing:"a using binding needs a pattern and an expression"
    in
    match pattern with
    | Some (pattern, _) -> using_ := (pattern, value) :: !using_
    | None -> fail_at written.first "a using binding needs a left arrow"
  in
  while accept_keyword cursor "using" do
    using_binding ();
    while accept cursor Lex.Bar do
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
  while keyword cursor "with" do
    if !withs <> [] && not !ordinary then enter cursor;
    ignore (take cursor);
    let with_expression ~starts_group =
      let written = expression cursor in
      let expression, inversion =
        split_inversion cursor written
          ~missing:"an inline with needs a pattern and an expression"
      in
      let binder =
        if accept_keyword cursor "in" then Some (name cursor) else None
      in
      (match inversion with
      | Some (_, arrow) when !ordinary ->
          fail_at arrow "an inline with item cannot follow an ordinary one"
      | None -> ordinary := true
      | Some _ -> ());
      { expression; binder; inversion; starts_group; rewrites_after = [] }
    in
    withs := with_expression ~starts_group:(!withs <> []) :: !withs;
    while accept cursor Lex.Bar do
      withs := with_expression ~starts_group:false :: !withs
    done;
    if (not !ordinary) && keyword cursor "rewrite" then
      match !withs with
      | final :: preceding ->
          withs := { final with rewrites_after = rewrites cursor } :: preceding
      | [] -> fail cursor "expected an inline with item before rewrite"
  done;
  List.rev !withs

let module_name cursor =
  if kind cursor = Lex.Name then qualified_name cursor
  else fail cursor "expected a module name"

(* [M e using (x)] after an [open]. *)
let opened_module cursor first =
  let name = module_name cursor in
  let arguments = module_arguments cursor in
  let directive = directive cursor in
  { token = first; decl = Open { name; arguments; directive } }

(* [unfolding x y] at the start of an [opaque] block. *)
let unfolding cursor first =
  ignore (take cursor);
  let names = ref [] in
  while kind cursor = Lex.Name do
    names := qualified_name cursor :: !names
  done;
  if !names = [] then fail cursor "expected a name to unfold";
  { token = first; decl = Unfolding (List.rev !names) }

(* [unquoteDecl x y = e], [unquoteDef x = e], or
   [unquoteDecl data D constructor c₁ c₂ = e]. *)
let unquote cursor first =
  let definition = word cursor "unquoteDef" in
  ignore (take cursor);
  let data = (not definition) && keyword cursor "data" in
  if data then ignore (take cursor);
  let names = ref [] in
  let read () =
    while kind cursor = Lex.Name do
      names := take cursor :: !names
    done
  in
  if data then (
    if kind cursor <> Lex.Name then fail cursor "expected a datatype name";
    names := [ take cursor ];
    if keyword cursor "constructor" then (
      ignore (take cursor);
      read ()))
  else read ();
  if !names = [] then fail cursor "expected a name to define";
  expect cursor Lex.Equals;
  let value = expression cursor in
  let kind =
    if definition then Unquote_def
    else if data then Unquote_data
    else Unquote_decl
  in
  { token = first; decl = Unquote { kind; names = List.rev !names; value } }

(* [pattern p x {y} = e], or a lone [pattern] record directive at the end of
   a record. *)
let pattern_synonym cursor first =
  ignore (take cursor);
  if kind cursor = Lex.End then { token = first; decl = Record_directive first }
  else
    let name = name cursor in
    let parameters = ref [] in
    let running = ref true in
    while !running do
      match kind cursor with
      | Lex.Name -> parameters := (take cursor, Explicit) :: !parameters
      | Lex.Left_brace | Lex.Left_instance ->
          let visibility = hidden_open cursor in
          if kind cursor <> Lex.Name then
            fail cursor "expected the name of a parameter";
          let parameter = take cursor in
          (* A hidden parameter can repeat its own name as a label.
             A pattern synonym cannot rename that parameter. *)
          let parameter =
            if visibility = Implicit && accept cursor Lex.Equals then (
              if kind cursor <> Lex.Name then
                fail cursor "expected the name of a parameter";
              if not (word cursor (Lex.text cursor.tokens parameter)) then
                fail cursor "a pattern synonym parameter cannot be renamed";
              take cursor)
            else parameter
          in
          close_group cursor visibility;
          parameters := (parameter, visibility) :: !parameters
      | _ -> running := false
    done;
    expect cursor Lex.Equals;
    let body = expression cursor in
    {
      token = first;
      decl = Pattern_synonym { name; parameters = List.rev !parameters; body };
    }

(* [syntax f x (λ y → B) = notation]: the notation of [f], with holes for
   its arguments and binders over them. *)
let syntax cursor first =
  ignore (take cursor);
  let name = name cursor in
  (* Agda: a syntax declaration is for a name with one name part. *)
  if String.contains (Lex.text cursor.tokens name) '_' then
    fail_at name
      "syntax declarations are allowed only for simple names (without holes)";
  let hole () =
    if kind cursor <> Lex.Name then fail cursor "expected the name of a hole";
    take cursor
  in
  let binding () =
    expect cursor Lex.Lambda;
    let binders = ref [] in
    while kind cursor = Lex.Name || kind cursor = Lex.Underscore do
      binders := take cursor :: !binders
    done;
    if !binders = [] then fail cursor "expected a binder name";
    expect cursor Lex.Arrow;
    (List.rev !binders, hole ())
  in
  let arguments = ref [] in
  while kind cursor <> Lex.Equals do
    let syntax_visibility, syntax_label, (syntax_binders, syntax_body) =
      match kind cursor with
      | Lex.Name | Lex.Underscore -> (Explicit, None, ([], take cursor))
      | Lex.Left_paren ->
          ignore (take cursor);
          let argument = binding () in
          expect cursor Lex.Right_paren;
          (Explicit, None, argument)
      | (Lex.Left_brace | Lex.Left_instance) as opening ->
          (* In syntax declarations Agda uses single-token instance
             delimiters. A label names the parameter, not a hole. *)
          let visibility, closing =
            if opening = Lex.Left_brace then (Implicit, Lex.Right_brace)
            else (Instance, Lex.Right_instance)
          in
          ignore (take cursor);
          let label =
            if
              kind cursor = Lex.Name
              && raw_kind cursor (cursor.position + 1) = Lex.Equals
            then (
              let label = take cursor in
              expect cursor Lex.Equals;
              Some label)
            else None
          in
          let argument =
            if kind cursor = Lex.Lambda then binding () else ([], hole ())
          in
          expect cursor closing;
          (visibility, label, argument)
      | _ -> fail cursor "expected an argument of the syntax declaration"
    in
    arguments :=
      { syntax_visibility; syntax_label; syntax_binders; syntax_body }
      :: !arguments
  done;
  expect cursor Lex.Equals;
  let notation = ref [] in
  while kind cursor <> Lex.End && kind cursor <> Lex.Semicolon do
    notation := take cursor :: !notation
  done;
  if !notation = [] then fail cursor "expected a notation";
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

(* The telescope of a module can interleave openings and let blocks
   with its parameters. *)
let rec module_telescope cursor =
  let params = ref (parameters cursor) in
  let running = ref true in
  while !running do
    if
      kind cursor = Lex.Left_paren
      && matches cursor (cursor.position + 1) "open"
    then (
      ignore (take cursor);
      let opened = opened_module cursor (take cursor) in
      expect cursor Lex.Right_paren;
      params :=
        !params @ [ local_entry (Local_open opened) ] @ parameters cursor)
    else if starts_parenthesized cursor "let" then (
      ignore (take cursor);
      let token = take cursor in
      let declarations = block cursor declaration in
      if declarations = [] then fail cursor "expected a let declaration";
      expect cursor Lex.Right_paren;
      params :=
        !params
        @ [ local_entry (Local_let (token, declarations)) ]
        @ parameters cursor)
    else running := false
  done;
  !params

(* [data D ps : A where cs] or [record R ps : A where fs] after its keyword:
   the name, parameters, signature, and members. A declaration needs a
   signature, members, or both. *)
and type_declaration cursor ~kind =
  ignore (take cursor);
  let erasure = optional_erasure cursor in
  let name = name cursor in
  let params = parameters cursor in
  let signature =
    if accept cursor Lex.Colon then Some (expression cursor) else None
  in
  if erasure <> None && signature = None then
    fail cursor "a quantity belongs on the type signature";
  let members =
    if accept_keyword cursor "where" then Some (block cursor declaration)
    else None
  in
  if signature = None && members = None then
    fail cursor ("expected a " ^ kind ^ " signature or definition");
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
  ignore (take cursor);
  let erasure = optional_erasure cursor in
  let name =
    match kind cursor with
    | Lex.Underscore ->
        ignore (take cursor);
        None
    | Lex.Name -> Some (qualified_name cursor)
    | _ -> fail cursor "expected a module name"
  in
  let params = module_telescope cursor in
  if accept cursor Lex.Equals then
    let name =
      match name with
      | Some name when name.first = name.last -> name.first
      | _ -> fail cursor "a module alias needs an unqualified name"
    in
    let target = application cursor in
    let directive = directive cursor in
    {
      token = first;
      decl = Module_alias { erasure; opened; name; params; target; directive };
    }
  else (
    if opened then fail cursor "expected a module application";
    if not (accept_keyword cursor "where") then
      fail cursor "expected module where";
    let body = block cursor declaration in
    { token = first; decl = Module { erasure; name; params; body } })

and fixity cursor first associativity =
  ignore (take cursor);
  let level = fixity_level cursor first in
  let names = ref [] in
  while kind cursor = Lex.Name do
    names := take cursor :: !names
  done;
  if !names = [] then fail cursor "expected an operator name";
  {
    token = first;
    decl = Fixity { associativity; level; names = List.rev !names };
  }

and clause_or_signature ?(erasure = None) ?(tactic = None) cursor first =
  let lhs = application cursor in
  if accept cursor Lex.Colon then signature cursor first lhs ~erasure ~tactic
  else (
    Option.iter
      (fun annotation ->
        fail_at annotation.at "unsupported syntax: erasure on a clause")
      erasure;
    Option.iter
      (fun (tactic : expr) ->
        fail_at tactic.first "unsupported syntax: a tactic on a clause")
      tactic;
    clause cursor first lhs)

and clause cursor first lhs =
  let with_patterns = ref [] in
  while accept cursor Lex.Bar do
    with_patterns := application cursor :: !with_patterns
  done;
  let rewrites = rewrites cursor in
  let using_ = using_bindings cursor in
  let depth = cursor.depth in
  let withs = withs cursor in
  let rhs =
    if accept cursor Lex.Equals then Some (expression cursor) else None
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
  if accept_keyword cursor "where" then
    let declarations =
      if keyword cursor "instance" && not (begins_line cursor cursor.position)
      then
        (* The instance declarations establish the layout after an inline
           keyword, which can be farther right than its contents. *)
        [ declaration cursor ]
      else block cursor declaration
    in
    Some (Local_where declarations)
  else if keyword cursor "module" then (
    let module_token = take cursor in
    let module_name =
      if accept cursor Lex.Underscore then None else Some (name cursor)
    in
    if not (accept_keyword cursor "where") then
      fail cursor "expected module where";
    let body = block cursor declaration in
    Some (Named_where { module_name; module_token; body }))
  else None

and declaration cursor = declaration_in ~interleaved:false cursor

and declaration_in ~interleaved cursor =
  enter cursor;
  spend cursor;
  let first = token_at cursor cursor.position in
  let block_of kind =
    ignore (take cursor);
    { token = first; decl = Block (kind, block cursor declaration) }
  in
  let result =
    match kind cursor with
    | Lex.Pragma ->
        cursor.has_imports_or_pragmas <- true;
        ignore (take cursor);
        { token = first; decl = Pragma }
    | Lex.At ->
        let erasure, tactic = attributes cursor in
        clause_or_signature ~erasure ~tactic cursor first
    | Lex.Keyword ->
        if
          interleaved && word cursor "data"
          && raw_kind cursor (cursor.position + 1) = Lex.Underscore
        then (
          ignore (take cursor);
          let name = take cursor in
          expect_word cursor "where";
          let constructors = Some (block cursor declaration) in
          {
            token = first;
            decl =
              Data
                {
                  erasure = None;
                  name;
                  params = [];
                  signature = None;
                  constructors;
                };
          })
        else if word cursor "data" then data cursor first
        else if word cursor "record" then
          if raw_kind cursor (cursor.position + 1) = Lex.Left_brace then
            clause_or_signature cursor first
          else record cursor first
        else if word cursor "module" then module_ cursor first ~opened:false
        else if word cursor "open" then (
          ignore (take cursor);
          if keyword cursor "import" then import cursor first ~opened:true
          else if keyword cursor "module" then module_ cursor first ~opened:true
          else opened_module cursor first)
        else if word cursor "import" then import cursor first ~opened:false
        else if word cursor "infix" then fixity cursor first Non
        else if word cursor "infixl" then fixity cursor first Left
        else if word cursor "infixr" then fixity cursor first Right
        else if word cursor "postulate" then block_of Postulate
        else if word cursor "primitive" then block_of Primitive
        else if word cursor "private" then block_of Private
        else if word cursor "abstract" then block_of Abstract
        else if word cursor "instance" then block_of Instance_block
        else if word cursor "mutual" then block_of Mutual
        else if word cursor "interleaved" then (
          ignore (take cursor);
          expect_word cursor "mutual";
          let inner = block cursor (declaration_in ~interleaved:true) in
          { token = first; decl = Block (Interleaved, inner) })
        else if word cursor "variable" then block_of Variable
        else if word cursor "field" then block_of Field
        else if word cursor "opaque" then block_of Opaque
        else if word cursor "macro" then block_of Macro
        else if word cursor "overlap" then block_of Overlap
        else if word cursor "unfolding" then unfolding cursor first
        else if word cursor "unquoteDecl" || word cursor "unquoteDef" then
          unquote cursor first
        else if word cursor "constructor" then (
          ignore (take cursor);
          { token = first; decl = Record_constructor (name cursor) })
        else if
          word cursor "inductive" || word cursor "coinductive"
          || word cursor "eta-equality"
          || word cursor "no-eta-equality"
        then { token = first; decl = Record_directive (take cursor) }
        else if word cursor "pattern" then pattern_synonym cursor first
        else if word cursor "syntax" then syntax cursor first
        else unsupported cursor ("declaration " ^ Lex.text cursor.tokens first)
    | Lex.End -> fail cursor "expected a declaration"
    | _ -> clause_or_signature cursor first
  in
  if
    kind cursor <> Lex.End
    && kind cursor <> Lex.Semicolon
    && raw_kind cursor cursor.position <> Lex.Right_brace
    && raw_kind cursor cursor.position <> Lex.Right_instance
    && raw_kind cursor cursor.position <> Lex.Right_paren
    && not (matches cursor cursor.position "in")
  then fail cursor "unexpected token after a declaration";
  leave cursor;
  result

and import cursor first ~opened =
  cursor.has_imports_or_pragmas <- true;
  let import_keyword = take cursor in
  let name = module_name cursor in
  let arguments = module_arguments cursor in
  let has_as = word cursor "as" in
  let alias =
    if has_as then (
      ignore (take cursor);
      match kind cursor with
      | Lex.Name -> Some (take cursor)
      | Lex.Underscore ->
          ignore (take cursor);
          None
      | _ -> fail cursor "expected a module alias")
    else None
  in
  let directive = directive cursor in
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
  raw_kind cursor cursor.position = Lex.Keyword
  && matches cursor cursor.position "module"
  &&
  let position = ref (cursor.position + 1) in
  let depth = ref 0 in
  let result = ref None in
  while !result = None do
    (match raw_kind cursor !position with
    | Lex.End -> result := Some false
    | Lex.Equals when !depth = 0 -> result := Some false
    | Lex.Left_paren | Lex.Left_brace -> incr depth
    | Lex.Right_paren | Lex.Right_brace -> decr depth
    | Lex.Left_instance -> depth := !depth + 2
    | Lex.Right_instance -> depth := !depth - 2
    | Lex.Keyword when !depth = 0 && matches cursor !position "where" ->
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
    if cursor.position >= cursor.count || header_follows cursor then
      running := false
    else
      let leads =
        match raw_kind cursor cursor.position with
        | Lex.Pragma -> true
        | Lex.Keyword ->
            matches cursor cursor.position "open"
            || matches cursor cursor.position "import"
        | _ -> false
      in
      if leads then (
        cursor.indent <- column_at cursor cursor.position;
        cursor.item <- cursor.position;
        leading := declaration cursor :: !leading;
        cursor.indent <- 0;
        cursor.item <- -1)
      else running := false
  done;
  List.rev !leading

let parse ?max_depth ?max_nodes tokens =
  if Lex.has_errors tokens then
    raise (Error { token = 0; message = "source contains lexical errors" });
  let cursor = cursor_of ?max_depth ?max_nodes tokens in
  cursor.declaration <- declaration;
  let leading = leading_declarations cursor in
  let file =
    if cursor.position < cursor.count && header_follows cursor then (
      cursor.item <- cursor.position;
      ignore (take cursor);
      let name =
        match raw_kind cursor cursor.position with
        | Lex.Name -> qualified_name cursor
        | Lex.Underscore ->
            let first = take cursor in
            { first; last = first; form = Underscore }
        | _ -> fail cursor "expected a module name"
      in
      cursor.item <- -1;
      cursor.indent <- 0;
      let params = module_telescope cursor in
      expect_word cursor "where";
      let body = block cursor declaration in
      {
        tokens;
        preamble = leading;
        header = Some (name, params);
        declarations = body;
        has_imports_or_pragmas = cursor.has_imports_or_pragmas;
        first_erasure = cursor.first_erasure;
        ignored_attributes = List.rev cursor.ignored_attributes;
      })
    else
      let body =
        if cursor.position < cursor.count then block cursor declaration else []
      in
      {
        tokens;
        preamble = [];
        header = None;
        declarations = leading @ body;
        has_imports_or_pragmas = cursor.has_imports_or_pragmas;
        first_erasure = cursor.first_erasure;
        ignored_attributes = List.rev cursor.ignored_attributes;
      }
  in
  if cursor.position < cursor.count then
    fail cursor "unexpected token after the module";
  file
