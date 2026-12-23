(* The parser's part of a dump: one row per concrete node, in the order the
   parser keeps its children, with the role the node has in its parent. *)

module Rows = Dump_rows

let row, token_ref, nested = Rows.(row, token_ref, nested)

(* {2 Names of alternatives} *)

let visibility = function
  | Parse.Explicit -> "explicit"
  | Parse.Implicit -> "implicit"
  | Parse.Instance -> "instance"

let block_name = function
  | Parse.Private -> "private"
  | Parse.Abstract -> "abstract"
  | Parse.Instance_block -> "instance"
  | Parse.Mutual -> "mutual"
  | Parse.Interleaved -> "interleaved_mutual"
  | Parse.Postulate -> "postulate"
  | Parse.Primitive -> "primitive"
  | Parse.Variable -> "variable"
  | Parse.Field -> "field"
  | Parse.Opaque -> "opaque"
  | Parse.Macro -> "macro"
  | Parse.Overlap -> "overlap"

let associativity_name = function
  | Parse.Left -> "left"
  | Parse.Right -> "right"
  | Parse.Non -> "non"

let unquote_name = function
  | Parse.Unquote_decl -> "unquote_decl"
  | Parse.Unquote_def -> "unquote_def"
  | Parse.Unquote_data -> "unquote_data"

let relevance irrelevant = if irrelevant then " irrelevant" else ""

(* {2 Nodes made of tokens} *)

let erasure rows ({ at; annotation; _ } : Parse.erasure) =
  token_ref rows "erasure" at;
  token_ref rows "quantity" annotation

let directive rows (value : Parse.directive) =
  let inner = nested rows in
  let item label ({ module_; name; _ } : Parse.item) =
    token_ref inner (if module_ then label ^ "/module" else label) name
  in
  let group label items =
    row rows label;
    List.iter (item "name") items
  in
  let rename ({ from; fixity; to_; _ } : Parse.rename) =
    item "from" from;
    Option.iter
      (fun ({ level; token; _ } : Parse.rename_fixity) ->
        token_ref inner (Printf.sprintf "fixity %.17g" level) token)
      fixity;
    token_ref inner "to" to_
  in
  Option.iter (group "using") value.using;
  if value.hiding <> [] then group "hiding" value.hiding;
  if value.renaming <> [] then row rows "renaming";
  List.iter rename value.renaming;
  if value.public_keywords <> [] then row rows "public"

let syntax_argument rows
    ({ syntax_visibility; syntax_label; syntax_binders; syntax_body } :
      Parse.syntax_argument) =
  if syntax_visibility <> Parse.Explicit then
    row rows ("syntax_argument " ^ visibility syntax_visibility);
  Option.iter (token_ref rows "label") syntax_label;
  match syntax_binders with
  | [] -> token_ref rows "hole" syntax_body
  | names ->
      row rows "syntax_binding";
      let inner = nested rows in
      List.iter (token_ref inner "name") names;
      token_ref inner "body" syntax_body

(* {2 Expressions} *)

let rec markup rows role ({ markup_first; markup_last; node } : Parse.markup) =
  let inner = nested rows in
  let spanning kind =
    Rows.spanning_row rows role kind markup_first markup_last
  in
  let children = List.iter (markup inner "child") in
  match node with
  | Html_element { tag; attributes; children = body } ->
      spanning (if body = None then "void_element" else "element");
      token_ref inner "tag" tag;
      List.iter (markup_attribute inner) attributes;
      Option.iter children body
  | Html_text _ -> spanning "text"
  | Html_splice body ->
      spanning "splice";
      expression inner "body" body
  | Html_nested element ->
      spanning "nested";
      markup inner "body" element
  | Html_fragment body ->
      spanning "fragment";
      children body

and markup_attribute rows ({ attribute; value } : Parse.markup_attribute) =
  token_ref rows "attribute" attribute;
  match value with
  | Html_quoted token -> token_ref (nested rows) "string" token
  | Html_braced braced -> markup (nested rows) "value" braced
  | Html_bare -> ()

and expression rows role ({ first; last; form } : Parse.expr) =
  let inner = nested rows in
  let node kind = Rows.spanning_row rows role kind first last in
  let child = expression inner in
  let wrap kind role body =
    node kind;
    child role body
  in
  let named kind name role body =
    node kind;
    token_ref inner "name" name;
    child role body
  in
  let pair kind (left_role, left) (right_role, right) =
    node kind;
    child left_role left;
    child right_role right
  in
  let binder kind bindings body =
    node kind;
    List.iter (binding inner) bindings;
    child "body" body
  in
  match form with
  | Ident -> node "ident"
  | Literal -> node "literal"
  | Float -> node "float"
  | Question -> node "question"
  | Underscore -> node "underscore"
  | Absurd -> node "absurd"
  | Ellipsis -> node "ellipsis"
  | Quote -> node "quote"
  | Generated key -> node ("generated " ^ string_of_int key)
  | Raw_app arguments ->
      node "raw_app";
      List.iter (child "argument") arguments
  | Paren body -> wrap "paren" "body" body
  | Braces body -> wrap "braces" "body" body
  | Double_braces body -> wrap "double_braces" "body" body
  | Dot body -> wrap "dot" "body" body
  | Named (name, body) -> named "named" name "value" body
  | As (name, body) -> named "as" name "pattern" body
  | Lambda (bindings, body) -> binder "lambda" bindings body
  | Absurd_lambda kind -> node ("absurd_lambda " ^ visibility kind)
  | Ext_lambda (quantity, clauses) ->
      node "ext_lambda";
      Option.iter (erasure inner) quantity;
      List.iter (lambda_clause inner "lambda_clause") clauses
  | Pi (bindings, body) -> binder "pi" bindings body
  | Arrow (left, right) -> pair "arrow" ("domain", left) ("codomain", right)
  | Erased_arrow (quantity, left, right) ->
      node "erased_arrow";
      erasure inner quantity;
      child "domain" left;
      child "codomain" right
  | Equal (left, right) -> pair "equal" ("left", left) ("right", right)
  | Let (declarations, body) ->
      node "let";
      List.iter (declaration inner) declarations;
      child "body" body
  | Record_expr fields ->
      node "record_expr";
      List.iter (record_field inner) fields
  | Record_update (original, fields) ->
      node "record_update";
      child "base" original;
      List.iter (record_field inner) fields
  | Record_from_modules (fields, modules) ->
      node "record_expr";
      record_entries inner fields modules
  | Idiom alternatives ->
      node "idiom";
      List.iter (child "body") alternatives
  | Html root ->
      node "html";
      markup inner "root" root
  | Do (statements, body) | Do_continuation (statements, body) -> (
      node "do";
      List.iter (do_statement inner) statements;
      match body with
      | Do_result result -> child "result" result
      | Do_absurd { pattern; arrow; value } ->
          do_match inner pattern arrow value)

and record_field rows (name, body) =
  token_ref rows "field" name;
  expression (nested rows) "value" body

and module_fields rows (entry : Parse.module_assignment) =
  let inner = nested rows in
  row rows "module_fields";
  expression inner "module" entry.module_name;
  List.iter (expression inner "argument") entry.arguments;
  directive inner entry.directive

(* The fields and module assignments of a record expression, in source
   order. *)
and record_entries rows fields modules =
  match (fields, modules) with
  | [], _ -> List.iter (module_fields rows) modules
  | _, [] -> List.iter (record_field rows) fields
  | ((name, _) as field) :: rest, (source : Parse.module_assignment) :: _
    when name < source.module_name.first ->
      record_field rows field;
      record_entries rows rest modules
  | _, source :: rest ->
      module_fields rows source;
      record_entries rows fields rest

and do_statement rows = function
  | Parse.Do_then value -> expression rows "then" value
  | Parse.Do_let (token, declarations) ->
      token_ref rows "let" token;
      List.iter (declaration (nested rows)) declarations
  | Parse.Do_bind { name; arrow; value } ->
      let inner = nested rows in
      token_ref rows "bind" name;
      token_ref inner "arrow" arrow;
      expression inner "value" value
  | Parse.Do_match { pattern; arrow; value; alternatives } ->
      do_match rows pattern arrow value;
      List.iter (lambda_clause (nested rows) "alternative") alternatives

(* [p ← e] in a [do] block, as a statement or as the final one. *)
and do_match rows pattern arrow value =
  let inner = nested rows in
  expression rows "match" pattern;
  token_ref inner "arrow" arrow;
  expression inner "value" value

and lambda_clause rows role ({ patterns; body; _ } : Parse.lam_clause) =
  let inner = nested rows in
  row rows role;
  List.iter (expression inner "pattern") patterns;
  Option.iter (expression inner "body") body

and binding rows (value : Parse.binding) =
  let inner = nested rows in
  let optional role = Option.iter (expression inner role) in
  row rows
    ("binding " ^ visibility value.visibility ^ relevance value.irrelevant);
  Option.iter (erasure inner) value.erasure;
  optional "tactic" value.tactic;
  List.iter (token_ref inner "name") value.names;
  optional "pattern" value.pattern;
  optional "type" value.type_;
  match value.local with
  | None -> ()
  | Some (Local_open opened) -> declaration inner opened
  | Some (Local_let (token, declarations)) ->
      token_ref inner "let" token;
      List.iter (declaration inner) declarations

(* {2 Declarations} *)

and declaration rows ({ token; decl; _ } : Parse.declaration) =
  let inner = nested rows in
  let node kind = Rows.anchored_row rows kind token in
  let quantity = Option.iter (erasure inner) in
  let name = token_ref inner "name" in
  let names = List.iter name in
  let child = expression inner in
  let optional role = Option.iter (child role) in
  let children role = List.iter (child role) in
  let bindings = List.iter (binding inner) in
  let declarations = List.iter (declaration inner) in
  let members role body =
    row inner role;
    List.iter (declaration (nested inner)) body
  in
  match decl with
  | Signature signature ->
      node
        ("signature "
        ^ visibility signature.visibility
        ^ relevance signature.irrelevant);
      quantity signature.erasure;
      optional "tactic" signature.tactic;
      names signature.names;
      child "type" signature.type_
  | Clause written ->
      node "clause";
      clause inner written
  | Data { erasure; name = defined; params; signature; constructors } ->
      node "data";
      quantity erasure;
      name defined;
      bindings params;
      optional "type" signature;
      Option.iter (members "constructors") constructors
  | Record { erasure; name = defined; params; signature; body } ->
      node "record";
      quantity erasure;
      name defined;
      bindings params;
      optional "type" signature;
      Option.iter (members "record_body") body
  | Record_constructor constructor ->
      node "record_constructor";
      name constructor
  | Record_directive keyword ->
      node "record_directive";
      name keyword
  | Fixity { associativity; level; names = operators } ->
      let associativity = associativity_name associativity in
      node (Printf.sprintf "fixity %s %.17g" associativity level);
      names operators
  | Import import ->
      node (if import.opened then "open_import" else "import");
      child "module" import.name;
      children "argument" import.arguments;
      Option.iter (token_ref inner "alias") import.alias;
      directive inner import.directive
  | Open opening ->
      node "open";
      child "module" opening.name;
      children "argument" opening.arguments;
      directive inner opening.directive
  | Module { erasure; name = defined; params; body } ->
      node "module";
      quantity erasure;
      optional "name" defined;
      bindings params;
      declarations body
  | Module_alias alias ->
      node (if alias.opened then "open_module_alias" else "module_alias");
      quantity alias.erasure;
      name alias.name;
      bindings alias.params;
      child "target" alias.target;
      directive inner alias.directive
  | Block (kind, body) ->
      node ("block " ^ block_name kind);
      declarations body
  | Pragma -> node "pragma"
  | Pattern_synonym { name = defined; parameters; body } ->
      node "pattern_synonym";
      name defined;
      List.iter
        (fun (parameter, kind) ->
          token_ref inner ("parameter " ^ visibility kind) parameter)
        parameters;
      child "pattern" body
  | Syntax { name = defined; arguments; notation } ->
      node "syntax";
      name defined;
      List.iter (syntax_argument inner) arguments;
      List.iter (token_ref inner "notation") notation
  | Unquote { kind; names = defined; value } ->
      node (unquote_name kind);
      names defined;
      child "value" value
  | Unfolding unfolded ->
      node "unfolding";
      children "name" unfolded

and clause rows (value : Parse.clause) =
  let child = expression rows in
  child "lhs" value.lhs;
  List.iter (child "with_pattern") value.with_patterns;
  List.iter (child "rewrite") value.rewrites;
  List.iter
    (fun (pattern, value) ->
      child "using_pattern" pattern;
      child "using_value" value)
    value.using_;
  List.iter (with_expression rows) value.withs;
  Option.iter (child "rhs") value.rhs;
  Option.iter (where_block rows) value.where_

and where_block rows block =
  let inner = nested rows in
  match block with
  | Parse.Local_where body ->
      row rows "where";
      List.iter (declaration inner) body
  | Parse.Named_where { module_token; module_name; body; _ } ->
      token_ref rows "where_module" module_token;
      Option.iter (token_ref inner "name") module_name;
      List.iter (declaration inner) body

and with_expression rows (entry : Parse.with_expr) =
  let inner = nested rows in
  row rows (if entry.starts_group then "with_group" else "with");
  Option.iter (token_ref inner "binder") entry.binder;
  expression inner "expression" entry.expression;
  Option.iter
    (fun (pattern, token) ->
      expression inner "inversion" pattern;
      token_ref inner "inversion_name" token)
    entry.inversion;
  List.iter (expression inner "rewrite") entry.rewrites_after

(* {2 Files} *)

let file rows syntax =
  let section = nested rows in
  let inner = nested section in
  row rows "concrete";
  let preamble = Parse.preamble syntax in
  if preamble <> [] then (
    row section "preamble";
    List.iter (declaration inner) preamble);
  Option.iter
    (fun (name, params) ->
      row section "module_header";
      expression inner "name" name;
      List.iter (binding inner) params)
    (Parse.header syntax);
  List.iter (declaration section) (Parse.declarations syntax)
