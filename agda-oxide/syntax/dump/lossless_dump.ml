type resource = Output_bytes | Nesting

exception Resource_exhausted of resource

type output = {
  buffer : Build.t;
  tokens : Lex.t;
  max_bytes : int;
  max_depth : int;
  spaces : string;
  hex_byte : bytes;
}

let room output = output.max_bytes - Build.length output.buffer

let reserve output length =
  if length > room output then raise (Resource_exhausted Output_bytes)

let append output text =
  reserve output (String.length text);
  Build.append output.buffer text

let append_slice output text first length =
  reserve output length;
  Build.append_slice output.buffer text ~start:first ~length

let start_row output depth name =
  if depth > output.max_depth then raise (Resource_exhausted Nesting);
  if depth > room output / 2 then raise (Resource_exhausted Output_bytes);
  let spaces = output.spaces in
  let count = depth * 2 in
  for _ = 1 to count / String.length spaces do
    append output spaces
  done;
  append_slice output spaces 0 (count mod String.length spaces);
  append output name

let range output first stop =
  append output (Printf.sprintf " %d..%d" first stop)

let row output depth name =
  start_row output depth name;
  append output "\n"

let token_range output index =
  let token = Lex.token output.tokens index in
  range output token.#start (token.#start + token.#length)

let token_ref output depth role index =
  start_row output depth role;
  token_range output index;
  append output "\n"

let quoted output text first stop =
  let hex = "0123456789abcdef" in
  let mutable run = first in
  append output "\"";
  for index = first to stop - 1 do
    let byte = text.[index] in
    if byte < ' ' || byte > '~' || byte = '"' || byte = '\\' then (
      append_slice output text run (index - run);
      (match byte with
      | '"' -> append output "\\\""
      | '\\' -> append output "\\\\"
      | '\r' -> append output "\\r"
      | '\n' -> append output "\\n"
      | '\t' -> append output "\\t"
      | _ ->
          let code = Char.code byte in
          Bytes.set output.hex_byte 2 hex.[code lsr 4];
          Bytes.set output.hex_byte 3 hex.[code land 15];
          reserve output 4;
          Build.append_bytes_slice output.buffer output.hex_byte ~start:0
            ~length:4);
      run <- index + 1)
  done;
  append_slice output text run (stop - run);
  append output "\""

let tree_kind = function
  | Tree.Root -> "root"
  | Tree.Group -> "group"
  | Tree.Text -> "text"
  | Tree.Space -> "space"
  | Tree.Comment -> "comment"
  | Tree.Delimiter -> "delimiter"
  | Tree.Error -> "error"

let lossless output =
  let source = Lex.source output.tokens in
  let bytes = Source.bytes source in
  let count = Lex.count output.tokens in
  (* Every input byte is printed at least once, and every leaf row adds
     at least sixteen bytes of labels, range, quoting, and indentation. *)
  reserve output (String.length bytes);
  if count > (room output - String.length bytes) / 16 then
    raise (Resource_exhausted Output_bytes);
  if output.max_depth < if count = 0 then 1 else 2 then
    raise (Resource_exhausted Nesting);
  let root =
    Tree.root (Lex.tree (Tree.create_store ~capacity:0) output.tokens)
  in
  let rec node depth index view =
    let kind = Tree.kind view in
    let first = Tree.offset view and stop = Tree.end_offset view in
    start_row output depth (tree_kind kind);
    match kind with
    | Tree.Root | Tree.Group ->
        range output first stop;
        append output "\n";
        let mutable next = index in
        for child = 0 to Tree.child_count view - 1 do
          match Tree.child view child with
          | Some view -> next <- node (depth + 1) next view
          | None -> assert false
        done;
        next
    | _ ->
        append output "/";
        append output (Lex.kind_name (Lex.kind output.tokens index));
        range output first stop;
        append output " ";
        quoted output bytes first stop;
        append output "\n";
        index + 1
  in
  row output 0 "tree";
  let seen = node 1 0 root in
  if seen <> count then failwith "Lossless_dump: tree and token count differ"

let diagnostics output =
  let name = function
    | Lex.Invalid_utf8 -> "invalid_utf8"
    | Lex.Invalid_literate -> "invalid_literate"
    | Lex.Control_character -> "control_character"
    | Lex.Invalid_name -> "invalid_name"
    | Lex.Unterminated_comment -> "unterminated_comment"
    | Lex.Unterminated_literal -> "unterminated_literal"
    | Lex.Unterminated_hole -> "unterminated_hole"
    | Lex.Unterminated_markup -> "unterminated_markup"
    | Lex.Unterminated_splice -> "unterminated_splice"
    | Lex.Invalid_markup -> "invalid_markup"
  in
  List.iter
    (fun (diagnostic : Lex.diagnostic) ->
      start_row output 0 "lexical ";
      append output (name diagnostic.error);
      range output diagnostic.start (diagnostic.start + diagnostic.length);
      append output "\n")
    (Lex.diagnostics output.tokens);
  let omitted = Lex.omitted_diagnostics output.tokens in
  if omitted > 0 then row output 0 (Printf.sprintf "lexical omitted %d" omitted)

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

let erasure output depth (entry : Parse.erasure) =
  token_ref output depth "erasure" entry.at;
  token_ref output depth "quantity" entry.annotation

let directive output depth (value : Parse.directive) =
  let item label (value : Parse.item) =
    token_ref output (depth + 1)
      (if value.module_ then label ^ "/module" else label)
      value.name
  in
  let group label items =
    row output depth label;
    List.iter (item "name") items
  in
  Option.iter (group "using") value.using;
  if value.hiding <> [] then group "hiding" value.hiding;
  if value.renaming <> [] then row output depth "renaming";
  List.iter
    (fun (rename : Parse.rename) ->
      item "from" rename.from;
      Option.iter
        (fun (fixity : Parse.rename_fixity) ->
          token_ref output (depth + 1)
            (Printf.sprintf "fixity %.17g" fixity.level)
            fixity.token)
        rename.fixity;
      token_ref output (depth + 1) "to" rename.to_)
    value.renaming;
  if value.public_keywords <> [] then row output depth "public"

(* The row of a node that spans the tokens from [first] to [last]. *)
let spanning_row output depth role kind first last =
  let first = Lex.token output.tokens first in
  let last = Lex.token output.tokens last in
  start_row output depth role;
  append output "/";
  append output kind;
  range output first.#start (last.#start + last.#length);
  append output "\n"

let syntax_argument output depth
    ({ syntax_visibility; syntax_label; syntax_binders; syntax_body } :
      Parse.syntax_argument) =
  if syntax_visibility <> Parse.Explicit then
    row output depth ("syntax_argument " ^ visibility syntax_visibility);
  Option.iter (token_ref output depth "label") syntax_label;
  match syntax_binders with
  | [] -> token_ref output depth "hole" syntax_body
  | names ->
      row output depth "syntax_binding";
      List.iter (token_ref output (depth + 1) "name") names;
      token_ref output (depth + 1) "body" syntax_body

let rec markup output depth role (value : Parse.markup) =
  let node kind =
    spanning_row output depth role kind value.markup_first value.markup_last
  in
  match value.node with
  | Html_element { tag; attributes; children } ->
      node (if children = None then "void_element" else "element");
      token_ref output (depth + 1) "tag" tag;
      List.iter
        (fun ({ attribute; value } : Parse.markup_attribute) ->
          token_ref output (depth + 1) "attribute" attribute;
          match value with
          | Html_quoted token -> token_ref output (depth + 2) "string" token
          | Html_braced braced -> markup output (depth + 2) "value" braced
          | Html_bare -> ())
        attributes;
      Option.iter (List.iter (markup output (depth + 1) "child")) children
  | Html_text _ -> node "text"
  | Html_splice body ->
      node "splice";
      expression output (depth + 1) "body" body
  | Html_nested element ->
      node "nested";
      markup output (depth + 1) "body" element
  | Html_fragment children ->
      node "fragment";
      List.iter (markup output (depth + 1) "child") children

and expression output depth role (value : Parse.expr) =
  let node kind = spanning_row output depth role kind value.first value.last in
  let nested role = expression output (depth + 1) role in
  let wrap kind body =
    node kind;
    nested "body" body
  in
  let binder kind bindings body =
    node kind;
    List.iter (binding output (depth + 1)) bindings;
    nested "body" body
  in
  match value.form with
  | Ident -> node "ident"
  | Literal -> node "literal"
  | Question -> node "question"
  | Underscore -> node "underscore"
  | Raw_app arguments ->
      node "raw_app";
      List.iter (nested "argument") arguments
  | Paren body -> wrap "paren" body
  | Braces body -> wrap "braces" body
  | Double_braces body -> wrap "double_braces" body
  | Named (name, body) ->
      node "named";
      token_ref output (depth + 1) "name" name;
      nested "value" body
  | Lambda (bindings, body) -> binder "lambda" bindings body
  | Absurd_lambda kind -> node ("absurd_lambda " ^ visibility kind)
  | Ext_lambda (quantity, clauses) ->
      node "ext_lambda";
      Option.iter (erasure output (depth + 1)) quantity;
      lambda_clauses output (depth + 1) "lambda_clause" clauses
  | Pi (bindings, body) -> binder "pi" bindings body
  | Arrow (left, right) ->
      node "arrow";
      nested "domain" left;
      nested "codomain" right
  | Erased_arrow (quantity, left, right) ->
      node "erased_arrow";
      erasure output (depth + 1) quantity;
      nested "domain" left;
      nested "codomain" right
  | Let (declarations, body) ->
      node "let";
      List.iter (declaration output (depth + 1)) declarations;
      nested "body" body
  | Dot body -> wrap "dot" body
  | As (name, body) ->
      node "as";
      token_ref output (depth + 1) "name" name;
      nested "pattern" body
  | Absurd -> node "absurd"
  | Record_expr fields ->
      node "record_expr";
      List.iter (record_field output (depth + 1)) fields
  | Record_update (original, fields) ->
      node "record_update";
      nested "base" original;
      List.iter (record_field output (depth + 1)) fields
  | Record_from_modules (fields, modules) ->
      node "record_expr";
      record_entries output (depth + 1) fields modules
  | Ellipsis -> node "ellipsis"
  | Idiom alternatives ->
      node "idiom";
      List.iter (nested "body") alternatives
  | Quote -> node "quote"
  | Float -> node "float"
  | Generated key -> node ("generated " ^ string_of_int key)
  | Html root ->
      node "html";
      markup output (depth + 1) "root" root
  | Equal (left, right) ->
      node "equal";
      nested "left" left;
      nested "right" right
  | Do (statements, body) | Do_continuation (statements, body) -> (
      node "do";
      List.iter (do_statement output (depth + 1)) statements;
      match body with
      | Parse.Do_result result -> nested "result" result
      | Parse.Do_absurd { pattern; arrow; value } ->
          do_match output (depth + 1) pattern arrow value)

and record_field output depth (name, body) =
  token_ref output depth "field" name;
  expression output (depth + 1) "value" body

and module_fields output depth (entry : Parse.module_assignment) =
  row output depth "module_fields";
  expression output (depth + 1) "module" entry.module_name;
  List.iter (expression output (depth + 1) "argument") entry.arguments;
  directive output (depth + 1) entry.directive

(* The fields and module assignments of a record expression, in source
   order. *)
and record_entries output depth fields modules =
  match (fields, modules) with
  | [], _ -> List.iter (module_fields output depth) modules
  | _, [] -> List.iter (record_field output depth) fields
  | ((name, _) as field) :: rest, (source : Parse.module_assignment) :: _
    when name < source.module_name.first ->
      record_field output depth field;
      record_entries output depth rest modules
  | _, source :: rest ->
      module_fields output depth source;
      record_entries output depth fields rest

and do_statement output depth = function
  | Parse.Do_then value -> expression output depth "then" value
  | Parse.Do_let (token, declarations) ->
      token_ref output depth "let" token;
      List.iter (declaration output (depth + 1)) declarations
  | Parse.Do_bind { name; arrow; value } ->
      token_ref output depth "bind" name;
      token_ref output (depth + 1) "arrow" arrow;
      expression output (depth + 1) "value" value
  | Parse.Do_match { pattern; arrow; value; alternatives } ->
      do_match output depth pattern arrow value;
      lambda_clauses output (depth + 1) "alternative" alternatives

(* [p ← e] in a [do] block, as a statement or as the final one. *)
and do_match output depth pattern arrow value =
  expression output depth "match" pattern;
  token_ref output (depth + 1) "arrow" arrow;
  expression output (depth + 1) "value" value

and lambda_clauses output depth role clauses =
  List.iter
    (fun (clause : Parse.lam_clause) ->
      row output depth role;
      List.iter (expression output (depth + 1) "pattern") clause.patterns;
      Option.iter (expression output (depth + 1) "body") clause.body)
    clauses

and binding output depth (value : Parse.binding) =
  let attributes = if value.irrelevant then " irrelevant" else "" in
  row output depth ("binding " ^ visibility value.visibility ^ attributes);
  Option.iter (erasure output (depth + 1)) value.erasure;
  Option.iter (expression output (depth + 1) "tactic") value.tactic;
  List.iter (token_ref output (depth + 1) "name") value.names;
  Option.iter (expression output (depth + 1) "pattern") value.pattern;
  Option.iter (expression output (depth + 1) "type") value.type_;
  match value.local with
  | None -> ()
  | Some (Local_open opened) -> declaration output (depth + 1) opened
  | Some (Local_let (token, declarations)) ->
      token_ref output (depth + 1) "let" token;
      List.iter (declaration output (depth + 1)) declarations

and declaration output depth (value : Parse.declaration) =
  let node kind =
    start_row output depth kind;
    append output " anchor";
    token_range output value.token;
    append output "\n"
  in
  let next = depth + 1 in
  let expr role = expression output next role in
  let name role = token_ref output next role in
  let bindings bindings = List.iter (binding output next) bindings in
  let declarations declarations =
    List.iter (declaration output next) declarations
  in
  let members role declarations =
    row output next role;
    List.iter (declaration output (next + 1)) declarations
  in
  (* A data or record type: its name, parameters, and optional signature and
     members. *)
  let type_declaration kind quantity index params signature role body =
    node kind;
    Option.iter (erasure output next) quantity;
    name "name" index;
    bindings params;
    Option.iter (expr "type") signature;
    Option.iter (members role) body
  in
  let applied_module module_ arguments =
    expr "module" module_;
    List.iter (expr "argument") arguments
  in
  match value.decl with
  | Signature
      {
        names;
        type_;
        irrelevant;
        visibility = kind;
        erasure = quantity;
        tactic;
      } ->
      node
        ("signature " ^ visibility kind
        ^ if irrelevant then " irrelevant" else "");
      Option.iter (erasure output next) quantity;
      Option.iter (expr "tactic") tactic;
      List.iter (name "name") names;
      expr "type" type_
  | Clause written ->
      node "clause";
      clause output next written
  | Data { erasure = quantity; name = index; params; signature; constructors }
    ->
      type_declaration "data" quantity index params signature "constructors"
        constructors
  | Record { erasure = quantity; name = index; params; signature; body } ->
      type_declaration "record" quantity index params signature "record_body"
        body
  | Record_constructor index ->
      node "record_constructor";
      name "name" index
  | Record_directive index ->
      node "record_directive";
      name "name" index
  | Fixity { associativity; level; names } ->
      let association =
        match associativity with
        | Left -> "left"
        | Right -> "right"
        | Non -> "non"
      in
      node (Printf.sprintf "fixity %s %.17g" association level);
      List.iter (name "name") names
  | Import { opened; name = module_; arguments; alias; directive = options; _ }
    ->
      node (if opened then "open_import" else "import");
      applied_module module_ arguments;
      Option.iter (name "alias") alias;
      directive output next options
  | Open { name = module_; arguments; directive = options } ->
      node "open";
      applied_module module_ arguments;
      directive output next options
  | Module { erasure = quantity; name = module_; params; body } ->
      node "module";
      Option.iter (erasure output next) quantity;
      Option.iter (expr "name") module_;
      bindings params;
      declarations body
  | Module_alias
      {
        erasure = quantity;
        opened;
        name = index;
        params;
        target;
        directive = options;
      } ->
      node (if opened then "open_module_alias" else "module_alias");
      Option.iter (erasure output next) quantity;
      name "name" index;
      bindings params;
      expr "target" target;
      directive output next options
  | Block (kind, body) ->
      node ("block " ^ block_name kind);
      declarations body
  | Pragma -> node "pragma"
  | Pattern_synonym { name = index; parameters; body } ->
      node "pattern_synonym";
      name "name" index;
      List.iter
        (fun (index, kind) -> name ("parameter " ^ visibility kind) index)
        parameters;
      expr "pattern" body
  | Syntax { name = index; arguments; notation } ->
      node "syntax";
      name "name" index;
      List.iter (syntax_argument output next) arguments;
      List.iter (name "notation") notation
  | Unquote { kind; names; value } ->
      node
        (match kind with
        | Unquote_decl -> "unquote_decl"
        | Unquote_def -> "unquote_def"
        | Unquote_data -> "unquote_data");
      List.iter (name "name") names;
      expr "value" value
  | Unfolding names ->
      node "unfolding";
      List.iter (expr "name") names

and clause output depth (value : Parse.clause) =
  let expr role = expression output depth role in
  expr "lhs" value.lhs;
  List.iter (expr "with_pattern") value.with_patterns;
  List.iter (expr "rewrite") value.rewrites;
  List.iter
    (fun (pattern, value) ->
      expr "using_pattern" pattern;
      expr "using_value" value)
    value.using_;
  List.iter (with_expression output depth) value.withs;
  Option.iter (expr "rhs") value.rhs;
  match value.where_ with
  | None -> ()
  | Some (Local_where body) ->
      row output depth "where";
      List.iter (declaration output (depth + 1)) body
  | Some (Named_where { module_token; module_name; body; _ }) ->
      token_ref output depth "where_module" module_token;
      Option.iter (token_ref output (depth + 1) "name") module_name;
      List.iter (declaration output (depth + 1)) body

and with_expression output depth (entry : Parse.with_expr) =
  let next = depth + 1 in
  row output depth (if entry.starts_group then "with_group" else "with");
  Option.iter (token_ref output next "binder") entry.binder;
  expression output next "expression" entry.expression;
  Option.iter
    (fun (pattern, token) ->
      expression output next "inversion" pattern;
      token_ref output next "inversion_name" token)
    entry.inversion;
  List.iter (expression output next "rewrite") entry.rewrites_after

let concrete output syntax =
  row output 0 "concrete";
  let preamble = Parse.preamble syntax in
  if preamble <> [] then (
    row output 1 "preamble";
    List.iter (declaration output 2) preamble);
  Option.iter
    (fun (name, params) ->
      row output 1 "module_header";
      expression output 2 "name" name;
      List.iter (binding output 2) params)
    (Parse.header syntax);
  List.iter (declaration output 1) (Parse.declarations syntax)

let dump ?(max_bytes = 1024 * 1024) ?(max_depth = 256) tokens syntax =
  if max_bytes < 0 || max_depth < 0 then
    invalid_arg "Lossless_dump: negative limit";
  let output =
    {
      buffer =
        Build.create ~initial_capacity:(min max_bytes 256) ~limit:max_bytes;
      tokens;
      max_bytes;
      max_depth;
      spaces = String.make 64 ' ';
      hex_byte = Bytes.of_string "\\x00";
    }
  in
  row output 0 "agx-ir lossless v1";
  lossless output;
  diagnostics output;
  (match syntax with
  | Some syntax -> concrete output syntax
  | None -> row output 0 "concrete unavailable");
  Build.contents output.buffer

let render ?max_bytes ?max_depth syntax =
  dump ?max_bytes ?max_depth (Parse.tokens syntax) (Some syntax)

let render_tokens ?max_bytes ?max_depth tokens =
  dump ?max_bytes ?max_depth tokens None
