(* Document symbols, import links, folding ranges and syntax selections from
   the current document's lossless token stream and parsed declarations. *)

(* Symbol kinds of the protocol. *)
let module_kind = 2
let field_kind = 8
let constructor_kind = 9
let type_kind = 10
let function_kind = 12

(* One protocol symbol for a declared name, located at its token. *)
let symbol document ~name ~kind ~start ~length =
  Wire.object_
    [
      ("name", Json.string name);
      ("kind", Json.int kind);
      ( "location",
        Wire.object_
          [
            ("uri", Json.string (Workspace.uri document));
            ("range", Wire.range document start length);
          ] );
    ]

(* What [describe] says about the parsed document, or an empty array when it
   does not parse. *)
let of_syntax document (describe @ local) =
  match Workspace.syntax document with
  | Error error when error.kind = Check.Resource -> Wire.resource ()
  | Error _ -> Json.array []
  | Ok syntax -> describe syntax

(* The symbols of one reply, newest first, and what is left of its limits. *)
type symbols = {
  document : Workspace.document;
  tokens : Lex.t;
  mutable found : Json.t list;
  mutable remaining_count : int;
  mutable remaining_bytes : int;
}

let add_symbol symbols kind name =
  let token = Lex.token symbols.tokens name in
  let start = token.#start and length = token.#length in
  if symbols.remaining_count = 0 || length > symbols.remaining_bytes then
    Wire.resource ();
  symbols.remaining_count <- symbols.remaining_count - 1;
  symbols.remaining_bytes <- symbols.remaining_bytes - length;
  let name =
    Option.get (Source.slice (Workspace.source symbols.document) ~start ~length)
  in
  symbols.found <-
    symbol symbols.document ~name ~kind ~start ~length :: symbols.found

let add_signature symbols kind (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature { names; _ } -> List.iter (add_symbol symbols kind) names
  | _ -> ()

let rec add_constructor symbols (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Block (_, inner) -> List.iter (add_constructor symbols) inner
  | _ -> add_signature symbols constructor_kind declaration

let rec add_record_member symbols (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Record_constructor name -> add_symbol symbols constructor_kind name
  | Parse.Block (Parse.Field, fields) ->
      List.iter (add_signature symbols field_kind) fields
  | Parse.Block (Parse.Instance_block, members) ->
      List.iter (add_record_member symbols) members
  | _ -> ()

let rec add_declaration symbols (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature _ -> add_signature symbols function_kind declaration
  | Parse.Data { name; constructors; _ } ->
      add_symbol symbols type_kind name;
      List.iter (add_constructor symbols)
        (Option.value constructors ~default:[])
  | Parse.Record { name; body; _ } ->
      add_symbol symbols type_kind name;
      List.iter (add_record_member symbols) (Option.value body ~default:[])
  | Parse.Module { name; body; _ } ->
      Option.iter
        (fun (name : Parse.expr) -> add_symbol symbols module_kind name.last)
        name;
      List.iter (add_declaration symbols) body
  | Parse.Block (_, inner) -> List.iter (add_declaration symbols) inner
  | _ -> ()

let symbols document =
  of_syntax document (fun syntax ->
      let symbols =
        {
          document;
          tokens = Parse.tokens syntax;
          found = [];
          remaining_count = 1024;
          remaining_bytes = 1024 * 1024;
        }
      in
      List.iter (add_declaration symbols) (Parse.declarations syntax);
      Json.array (List.rev symbols.found))

let rec last_significant tokens first last =
  if last < first || not (Lex.is_trivia (Lex.kind tokens last)) then last
  else last_significant tokens first (last - 1)

let children (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Module { body; _ } | Parse.Block (_, body) -> body
  | Parse.Data { constructors = Some body; _ }
  | Parse.Record { body = Some body; _ }
  | Parse.Clause
      {
        where_ = Some (Parse.Local_where body | Parse.Named_where { body; _ });
        _;
      } ->
      body
  | _ -> []

let max_syntax_visits = 262_144

(* Visit the imported name only. A module header, an alias, a plain [open]
   and a qualified use may all resolve to a module too. *)
let document_links document ~(target @ local) =
  of_syntax document (fun syntax ->
      let tokens = Parse.tokens syntax in
      let visits = ref max_syntax_visits in
      let imports = ref 1024 in
      let bytes = ref (1024 * 1024) in
      let links = ref [] in
      let emit (name : Parse.expr) =
        if !imports = 0 then Wire.resource ();
        decr imports;
        let start = (Lex.token tokens name.first).#start in
        let last = Lex.token tokens name.last in
        let length = last.#start + last.#length - start in
        match target ~start ~length with
        | None -> ()
        | Some uri ->
            if String.length uri > !bytes then Wire.resource ();
            bytes := !bytes - String.length uri;
            links :=
              Wire.object_
                [
                  ("range", Wire.range document start length);
                  ("target", Json.string uri);
                ]
              :: !links
      in
      let rec visit (items : Parse.declaration list) =
        match items with
        | [] -> ()
        | item :: rest ->
            if !visits = 0 then Wire.resource ();
            decr visits;
            (match item.decl with
            | Parse.Import { name; _ } -> emit name
            | _ -> visit (children item));
            visit rest
      in
      visit (Parse.declarations syntax);
      Json.array (List.rev !links))
  [@nontail]

let max_folding_ranges = 1024

(* The line folds of one reply, newest first. Each starts on a later line than
   the one before it, so a line has only its outermost fold. *)
type folds = {
  tokens : Lex.t;
  positions : Index.t;
  mutable ranges : Json.t list;
  mutable previous_start : int;
  mutable remaining : int;
}

let token_line tokens token = Lex.line tokens token - 1

(* Fold the tokens [first] to [last], ending at [line_limit] at the latest. *)
let add_fold folds ~first ~last ~line_limit =
  if first <= last then
    let start_line = token_line folds.tokens first in
    let final = Lex.token folds.tokens last in
    let stop =
      Index.position folds.positions ~offset:(final.#start + final.#length - 1)
    in
    let end_line = min line_limit stop.#line in
    if start_line < end_line && start_line > folds.previous_start then (
      folds.remaining <- folds.remaining - 1;
      folds.previous_start <- start_line;
      folds.ranges <-
        Wire.object_
          [ ("startLine", Json.int start_line); ("endLine", Json.int end_line) ]
        :: folds.ranges)

(* Fold each declaration with a body, and the declarations inside it. The last
   of them ends at the token [last]. *)
let rec fold_declarations folds ~last ~line_limit = function
  | (declaration : Parse.declaration) :: rest when folds.remaining > 0 ->
      let tokens = folds.tokens in
      let first = declaration.token in
      let stop, stop_line =
        match rest with
        | next :: _ ->
            (* Whole-line folds leave a following sibling's line visible. *)
            ( last_significant tokens first (next.token - 1),
              min line_limit (token_line tokens next.token - 1) )
        | [] -> (last, line_limit)
      in
      (match children declaration with
      | [] -> ()
      | body ->
          add_fold folds ~first ~last:stop ~line_limit:stop_line;
          fold_declarations folds ~last:stop ~line_limit:stop_line body);
      fold_declarations folds ~last ~line_limit rest
  | _ -> ()

let folding_ranges ~limit document =
  if limit = 0 then Json.array []
  else
    of_syntax document (fun syntax ->
        let tokens = Parse.tokens syntax in
        let folds =
          {
            tokens;
            positions = Workspace.positions document;
            ranges = [];
            previous_start = -1;
            remaining = limit;
          }
        in
        fold_declarations folds
          ~last:(last_significant tokens 0 (Lex.count tokens - 1))
          ~line_limit:max_int
          (Parse.declarations syntax);
        Json.array (List.rev folds.ranges))

(* A requested position with its selection so far, built outside in. The
   traversal sorts references to these cursors, leaving the request order and
   repeated positions intact. *)
type selection = {
  offset : int;
  mutable start : int;
  mutable stop : int;
  mutable depth : int;
  mutable result : Json.t;
}

(* Each range costs at most 16 JSON nodes including its field names.
   64 cursors with 64 levels fit both the node and depth limits. *)
let max_positions = 64
let max_depth = 64

let lower_bound count (before @ local) =
  let rec search low high =
    if low = high then low
    else
      let middle = low + ((high - low) / 2) in
      if before middle then search (middle + 1) high else search low middle
  in
  search 0 count [@nontail]

let narrow document cursor start stop =
  if
    start >= cursor.start && stop <= cursor.stop
    && (start <> cursor.start || stop <> cursor.stop)
  then (
    if cursor.depth = max_depth then Wire.resource ();
    cursor.depth <- cursor.depth + 1;
    cursor.start <- start;
    cursor.stop <- stop;
    cursor.result <-
      Wire.object_
        [
          ("range", Wire.range document start (stop - start));
          ("parent", cursor.result);
        ])

(* A traversal of only the syntax that contains a requested position. The
   cursors are sorted by offset. *)
type traversal = {
  document : Workspace.document;
  tokens : Lex.t;
  cursors : selection array;
  mutable remaining : int;
}

let visit traversal =
  if traversal.remaining = 0 then Wire.resource ();
  traversal.remaining <- traversal.remaining - 1

(* Narrow the cursors within the tokens [first] to [last], and return whether
   there are any. *)
let select { document; tokens; cursors; _ } first last =
  let count = Array.length cursors in
  let start = (Lex.token tokens first).#start in
  let final = Lex.token tokens last in
  let stop = final.#start + final.#length in
  let index = lower_bound count (fun i -> cursors.(i).offset < start) in
  let rec apply i =
    if i < count && cursors.(i).offset < stop then (
      narrow document cursors.(i) start stop;
      apply (i + 1))
    else i > index
  in
  apply index

(* Expressions carry inclusive token intervals. *)
let rec select_expression traversal (expr : Parse.expr) =
  let expression = select_expression traversal in
  let field (_, value) = expression value in
  visit traversal;
  if select traversal expr.first expr.last then
    match expr.form with
    | Parse.Raw_app parts | Parse.Idiom parts -> List.iter expression parts
    | Parse.Paren body
    | Parse.Braces body
    | Parse.Double_braces body
    | Parse.Named (_, body)
    | Parse.As (_, body)
    | Parse.Dot body
    | Parse.Let (_, body) ->
        expression body
    | Parse.Arrow (left, right)
    | Parse.Erased_arrow (_, left, right)
    | Parse.Equal (left, right) ->
        expression left;
        expression right
    | Parse.Pi (params, body) | Parse.Lambda (params, body) ->
        List.iter (select_binding traversal) params;
        expression body
    | Parse.Record_expr fields | Parse.Record_from_modules (fields, _) ->
        List.iter field fields
    | Parse.Record_update (base, fields) ->
        expression base;
        List.iter field fields
    | _ -> ()

and select_binding traversal (param : Parse.binding) =
  visit traversal;
  Option.iter (select_expression traversal) param.pattern;
  Option.iter (select_expression traversal) param.type_;
  Option.iter (select_expression traversal) param.tactic

(* The expressions written in a declaration itself, outside its body. *)
let select_head traversal (declaration : Parse.declaration) =
  let expression = select_expression traversal in
  let binding = select_binding traversal in
  match declaration.decl with
  | Parse.Signature { type_; _ } -> expression type_
  | Parse.Clause clause ->
      expression clause.lhs;
      List.iter expression clause.with_patterns;
      List.iter expression clause.rewrites;
      Option.iter expression clause.rhs
  | Parse.Data { params; signature; _ } | Parse.Record { params; signature; _ }
    ->
      List.iter binding params;
      Option.iter expression signature
  | Parse.Module { params; _ } -> List.iter binding params
  | Parse.Module_alias { target; _ } -> expression target
  | Parse.Import { name; arguments; _ } | Parse.Open { name; arguments; _ } ->
      expression name;
      List.iter expression arguments
  | Parse.Pattern_synonym { body; _ } -> expression body
  | Parse.Unquote { value; _ } -> expression value
  | _ -> ()

(* Declaration bounds follow the same sibling and trivia rules as folding. The
   declarations after the last cursor are not visited. *)
let rec select_declarations traversal ~last (items : Parse.declaration list) =
  let { tokens; cursors; _ } = traversal in
  let last_cursor = cursors.(Array.length cursors - 1).offset in
  match items with
  | [] -> ()
  | item :: _ when (Lex.token tokens item.token).#start > last_cursor -> ()
  | item :: rest ->
      let stop =
        match rest with
        | [] -> last
        | next :: _ -> last_significant tokens item.token (next.token - 1)
      in
      if item.token <= stop then (
        visit traversal;
        if select traversal item.token stop then (
          select_head traversal item;
          select_declarations traversal ~last:stop (children item)));
      select_declarations traversal ~last rest

let select_syntax document syntax cursors =
  let tokens = Parse.tokens syntax in
  let cursors = Array.of_list cursors in
  Array.sort (fun left right -> Int.compare left.offset right.offset) cursors;
  select_declarations
    { document; tokens; cursors; remaining = max_syntax_visits }
    ~last:(last_significant tokens 0 (Lex.count tokens - 1))
    (Parse.declarations syntax)

(* The innermost selection: the token at the cursor, or the cursor itself
   between tokens. *)
let select_token document tokens cursor =
  let index =
    lower_bound (Lex.count tokens) (fun i ->
        let token = Lex.token tokens i in
        token.#start + token.#length <= cursor.offset)
  in
  let token = Lex.token tokens index in
  match token.#kind with
  | Lex.Whitespace | Lex.Newline | Lex.Bom | Lex.End ->
      narrow document cursor cursor.offset cursor.offset
  | _ -> narrow document cursor token.#start (token.#start + token.#length)

let selection_ranges document positions =
  let positions =
    match positions with
    | Json.Array values ->
        if List.compare_length_with values max_positions > 0 then
          Wire.resource ();
        values
    | _ -> Wire.invalid "expected a positions array"
  in
  if positions = [] then Json.array []
  else
    let stop = Source.length (Workspace.source document) in
    let result = Wire.object_ [ ("range", Wire.range document 0 stop) ] in
    let cursors =
      List.map
        (fun value ->
          let offset = Wire.position_offset document value in
          { offset; start = 0; stop; depth = 1; result })
        positions
    in
    (match Workspace.syntax document with
    | Ok syntax -> select_syntax document syntax cursors
    | Error error when error.kind = Check.Resource -> Wire.resource ()
    | Error _ -> ());
    (match Workspace.tokens document with
    | Ok tokens -> List.iter (select_token document tokens) cursors
    | Error error when error.kind = Check.Resource -> Wire.resource ()
    | Error _ ->
        List.iter
          (fun cursor -> narrow document cursor cursor.offset cursor.offset)
          cursors);
    Json.array (List.map (fun cursor -> cursor.result) cursors)
