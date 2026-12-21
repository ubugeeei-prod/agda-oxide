include Concrete

let split_inversion (cursor : Cursor.cursor) written ~missing =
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

(* The first item requires its keyword. Later items can repeat it or use
   a bar, as in [rewrite p | q rewrite r]. *)
let[@tail_mod_cons] rec nonempty_clause_items cursor keyword read =
  let item = read cursor in
  if Cursor.accept cursor Lex.Bar || Cursor.accept_keyword cursor keyword then
    item :: nonempty_clause_items cursor keyword read
  else [ item ]

let clause_items cursor keyword read =
  if Cursor.accept_keyword cursor keyword then
    nonempty_clause_items cursor keyword read
  else []

let rewrites cursor = clause_items cursor "rewrite" Grammar.expression

(* [using p ← e | q ← f]: patterns matched against values before the
   right-hand side. *)
let using_binding cursor =
  let written = Grammar.expression cursor in
  let value, pattern =
    split_inversion cursor written
      ~missing:"a using binding needs a pattern and an expression"
  in
  match pattern with
  | Some (pattern, _) -> (pattern, value)
  | None -> Cursor.fail_at written.first "a using binding needs a left arrow"

(* Agda's WithExprs uses Application3. A lambda or let can occur inside
   an atom, but cannot be the unparenthesized tail of the application. *)
let with_application cursor =
  Cursor.enter cursor;
  let require_atom () =
    if Grammar.starts_tail cursor || Cursor.kind cursor = Lex.Arrow then
      Cursor.fail cursor "parenthesize this expression in a with clause"
  in
  require_atom ();
  let first = Grammar.atom cursor in
  let result =
    if not (Grammar.starts_atom cursor) then first
    else
      let atoms = ref [ first ] in
      while Grammar.starts_atom cursor do
        atoms := Grammar.atom cursor :: !atoms
      done;
      Cursor.node cursor first.first (Raw_app (List.rev !atoms))
  in
  require_atom ();
  Cursor.leave cursor;
  result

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
      let written = with_application cursor in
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

(* An explicit empty unfolding list names no additional opaque blocks. *)
let unfolding cursor first =
  ignore (Cursor.take cursor);
  let names = ref [] in
  while Cursor.kind cursor = Lex.Name do
    names := Grammar.qualified_name cursor :: !names
  done;
  { token = first; decl = Unfolding (List.rev !names) }

let[@tail_mod_cons] rec unqualified_names cursor =
  if Cursor.kind cursor <> Lex.Name then []
  else
    let name = Cursor.take cursor in
    name :: unqualified_names cursor

(* [unquoteDecl x y = e], [unquoteDef x = e], or
   [unquoteDecl data D constructor c₁ c₂ = e]. *)
let unquote cursor first =
  let definition = Cursor.word cursor "unquoteDef" in
  ignore (Cursor.take cursor);
  let kind =
    if definition then Unquote_def
    else if Cursor.accept_keyword cursor "data" then Unquote_data
    else Unquote_decl
  in
  let names =
    match kind with
    | Unquote_data ->
        if Cursor.kind cursor <> Lex.Name then
          Cursor.fail cursor "expected a datatype name";
        let name = Cursor.take cursor in
        if Cursor.accept_keyword cursor "constructor" then
          name :: unqualified_names cursor
        else [ name ]
    | Unquote_decl | Unquote_def ->
        let names = unqualified_names cursor in
        if names = [] then Cursor.fail cursor "expected a name to define";
        names
  in
  Cursor.expect cursor Lex.Equals;
  let value = Grammar.expression cursor in
  { token = first; decl = Unquote { kind; names; value } }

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
  match Cursor.kind cursor with
  | Lex.End | Lex.Semicolon | Lex.Right_brace | Lex.Right_instance
  | Lex.Right_paren ->
      true
  | _ -> Cursor.matches cursor cursor.position "in"

(* Lex.Keyword limits the copy to the fixed keyword vocabulary. Freeze the
   fresh buffer after its only write and lend it to the string match. *)
let[@inline always] keyword_spelling tokens first = exclave_
  let token = Lex.token tokens first in
  let copy = Bytes.create__stack token.#length in
  Bytes.blit_string
    (Source.bytes (Lex.source tokens))
    token.#start copy 0 token.#length;
  Bytes.unsafe_to_string copy

(* The token after [data] or [record] disambiguates the form even across a
   layout boundary. The selected parser still checks its own layout. *)
let next_raw_kind cursor = Cursor.raw_kind cursor (cursor.position + 1)

(* A module telescope may interleave ordinary parameters with parenthesized
   openings and let blocks. Reuse the final parameter list as the tail. *)
let[@tail_mod_cons] rec module_telescope cursor =
  let params = Grammar.parameters cursor in
  let opening =
    Cursor.kind cursor = Lex.Left_paren
    && Cursor.matches cursor (cursor.position + 1) "open"
  in
  if opening || Grammar.starts_parenthesized cursor "let" then (
    ignore (Cursor.take cursor);
    let token = Cursor.take cursor in
    let local =
      if opening then Local_open (opened_module cursor token)
      else
        let declarations = Cursor.block cursor declaration in
        if declarations = [] then
          Cursor.fail cursor "expected a let declaration";
        Local_let (token, declarations)
    in
    Cursor.expect cursor Lex.Right_paren;
    parameters_before_local cursor params (local_entry local))
  else params

(* Copy only this group, leaving the earlier parameters in place. *)
and[@tail_mod_cons] parameters_before_local cursor params entry =
  match params with
  | [] -> entry :: module_telescope cursor
  | param :: rest -> param :: parameters_before_local cursor rest entry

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
    let body = module_body cursor in
    { token = first; decl = Module { erasure; name; params; body } })

and module_body cursor =
  if not (Cursor.accept_keyword cursor "where") then
    Cursor.fail cursor "expected module where";
  Cursor.block cursor declaration

and fixity cursor first associativity =
  ignore (Cursor.take cursor);
  let level = Cursor.fixity_level cursor first in
  let names = unqualified_names cursor in
  if names = [] then Cursor.fail cursor "expected an operator name";
  { token = first; decl = Fixity { associativity; level; names } }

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

and clause (cursor : Cursor.cursor) first lhs =
  let with_patterns = ref [] in
  while Cursor.accept cursor Lex.Bar do
    with_patterns := Grammar.application cursor :: !with_patterns
  done;
  let rewrites = rewrites cursor in
  let using_ = clause_items cursor "using" using_binding in
  let depth = cursor.depth in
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
    Some (Local_where (Cursor.block cursor declaration))
  else if Cursor.keyword cursor "module" then
    let module_token = Cursor.take cursor in
    let module_name =
      if Cursor.accept cursor Lex.Underscore then None
      else Some (Cursor.name cursor)
    in
    let body = module_body cursor in
    Some (Named_where { module_name; module_token; body })
  else None

and declaration cursor = declaration_in ~interleaved:false cursor

and declaration_in ~interleaved cursor =
  Cursor.enter cursor;
  Cursor.spend cursor;
  let first = Cursor.token_at cursor cursor.position in
  let result =
    match Cursor.kind cursor with
    | Lex.Pragma ->
        cursor.has_imports_or_pragmas <- true;
        ignore (Cursor.take cursor);
        { token = first; decl = Pragma }
    | Lex.At ->
        let _, erasure, tactic =
          Grammar.attributes ~binder:false ~irrelevant:false cursor
        in
        clause_or_signature ~erasure ~tactic cursor first
    | Lex.Keyword when Lex.matches cursor.tokens first "data" ->
        if interleaved && next_raw_kind cursor = Lex.Underscore then
          interleaved_constructors cursor first
        else data cursor first
    | Lex.Keyword -> keyword_declaration cursor first
    | Lex.End -> Cursor.fail cursor "expected a declaration"
    | _ -> clause_or_signature cursor first
  in
  if not (ends_declaration cursor) then
    Cursor.fail cursor "unexpected token after a declaration";
  Cursor.leave cursor;
  result

and keyword_declaration cursor first =
  let block_of kind =
    ignore (Cursor.take cursor);
    { token = first; decl = Block (kind, Cursor.block cursor declaration) }
  in
  match keyword_spelling cursor.tokens first with
  | "record" when next_raw_kind cursor = Lex.Left_brace ->
      clause_or_signature cursor first
  | "record" -> record cursor first
  | "module" -> module_ cursor first ~opened:false
  | "open" -> open_declaration cursor first
  | "import" -> import cursor first ~opened:false
  | "infix" -> fixity cursor first Non
  | "infixl" -> fixity cursor first Left
  | "infixr" -> fixity cursor first Right
  | "postulate" -> block_of Postulate
  | "primitive" -> block_of Primitive
  | "private" -> block_of Private
  | "abstract" -> block_of Abstract
  | "instance" -> block_of Instance_block
  | "mutual" -> block_of Mutual
  | "interleaved" -> interleaved_mutual cursor first
  | "variable" -> block_of Variable
  | "field" -> block_of Field
  | "opaque" -> block_of Opaque
  | "macro" -> block_of Macro
  | "overlap" -> block_of Overlap
  | "unfolding" -> unfolding cursor first
  | "unquoteDecl" | "unquoteDef" -> unquote cursor first
  | "constructor" ->
      ignore (Cursor.take cursor);
      { token = first; decl = Record_constructor (Cursor.name cursor) }
  | "inductive" | "coinductive" | "eta-equality" | "no-eta-equality" ->
      { token = first; decl = Record_directive (Cursor.take cursor) }
  | "pattern" -> Notation.pattern_synonym cursor first
  | "syntax" -> Notation.syntax cursor first
  | _ ->
      Cursor.unsupported cursor ("declaration " ^ Lex.text cursor.tokens first)

and open_declaration cursor first =
  ignore (Cursor.take cursor);
  if Cursor.keyword cursor "import" then import cursor first ~opened:true
  else if Cursor.keyword cursor "module" then module_ cursor first ~opened:true
  else opened_module cursor first

and interleaved_mutual cursor first =
  ignore (Cursor.take cursor);
  Cursor.expect_word cursor "mutual";
  let inner = Cursor.block cursor (declaration_in ~interleaved:true) in
  { token = first; decl = Block (Interleaved, inner) }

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

and import (cursor : Cursor.cursor) first ~opened =
  cursor.has_imports_or_pragmas <- true;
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
  Cursor.raw_kind cursor cursor.position = Lex.Keyword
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

(* A semicolon after an import or open keeps the original layout
   column for the next item, including a headerless body. *)
let leading_declarations (cursor : Cursor.cursor) =
  let starts_item () =
    let position = cursor.position in
    match Cursor.raw_kind cursor position with
    | Lex.Pragma -> true
    | Lex.Keyword ->
        Cursor.matches cursor position "open"
        || Cursor.matches cursor position "import"
    | _ -> false
  in
  let leading = ref [] in
  while starts_item () do
    if cursor.indent = 0 then
      cursor.indent <- Cursor.column_at cursor cursor.position;
    cursor.item <- cursor.position;
    let pragma = Cursor.kind cursor = Lex.Pragma in
    leading := declaration cursor :: !leading;
    if (not pragma) && Cursor.accept cursor Lex.Semicolon then (
      if Cursor.kind cursor = Lex.End then
        Cursor.fail cursor "expected a declaration after the semicolon")
    else cursor.indent <- 0;
    cursor.item <- -1
  done;
  List.rev !leading

(* The parsed file, with the facts the cursor gathered while parsing it. *)
let file (cursor : Cursor.cursor) ~preamble ~header declarations =
  {
    tokens = cursor.tokens;
    preamble;
    header;
    declarations;
    has_imports_or_pragmas = cursor.has_imports_or_pragmas;
    first_erasure = cursor.first_erasure;
    relevance_attributes = List.rev cursor.relevance_attributes;
    ignored_attributes = List.rev cursor.ignored_attributes;
  }

(* [module M ps where ds] after the leading declarations. *)
let headed_file (cursor : Cursor.cursor) ~preamble =
  cursor.item <- cursor.position;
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
let headerless_file (cursor : Cursor.cursor) ~leading =
  let column = cursor.indent in
  cursor.indent <- 0;
  let body =
    if cursor.position < cursor.count then
      Cursor.block ~column cursor declaration
    else []
  in
  file cursor ~preamble:[] ~header:None (leading @ body)

let parse ?max_depth ?max_nodes tokens =
  if Lex.has_errors tokens then
    raise (Error { token = 0; message = "source contains lexical errors" });
  let cursor = Cursor.cursor_of ?max_depth ?max_nodes tokens in
  cursor.declaration <- declaration;
  let leading = leading_declarations cursor in
  let file =
    if cursor.position < cursor.count && header_follows cursor then
      headed_file cursor ~preamble:leading
    else headerless_file cursor ~leading
  in
  if cursor.position < cursor.count then
    Cursor.fail cursor "unexpected token after the module";
  file
