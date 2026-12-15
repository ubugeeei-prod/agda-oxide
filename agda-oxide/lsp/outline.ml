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

let symbols document =
  match Workspace.syntax document with
  | Error error when error.kind = Check.Resource -> Wire.resource ()
  | Error _ -> Json.array []
  | Ok syntax ->
      let declarations = Parse.declarations syntax in
      let tokens = Parse.tokens syntax in
      let source = Workspace.source document in
      let remaining = ref (1024 * 1024) in
      let count = ref 0 in
      let pending = ref [] in
      let emit name kind =
        if !count = 1024 then Wire.resource ();
        incr count;
        let token = Lex.token tokens name in
        if token.#length > !remaining then Wire.resource ();
        remaining := !remaining - token.#length;
        let name =
          Option.get
            (Source.slice source ~start:token.#start ~length:token.#length)
        in
        pending :=
          symbol document ~name ~kind ~start:token.#start ~length:token.#length
          :: !pending
      in
      let signatures kind (declaration : Parse.declaration) =
        match declaration.decl with
        | Parse.Signature { names; _ } ->
            List.iter (fun name -> emit name kind) names
        | _ -> ()
      in
      let rec constructor (declaration : Parse.declaration) =
        match declaration.decl with
        | Parse.Block (_, inner) -> List.iter constructor inner
        | _ -> signatures constructor_kind declaration
      in
      let rec member (declaration : Parse.declaration) =
        match declaration.decl with
        | Parse.Record_constructor name -> emit name constructor_kind
        | Parse.Block (Parse.Field, fields) ->
            List.iter (signatures field_kind) fields
        | Parse.Block (Parse.Instance_block, members) ->
            List.iter member members
        | _ -> ()
      in
      let rec visit (declaration : Parse.declaration) =
        match declaration.decl with
        | Parse.Signature _ -> signatures function_kind declaration
        | Parse.Data { name; constructors; _ } ->
            emit name type_kind;
            List.iter constructor (Option.value constructors ~default:[])
        | Parse.Record { name; body; _ } ->
            emit name type_kind;
            List.iter member (Option.value body ~default:[])
        | Parse.Module { name = Some name; body; _ } ->
            emit name.last module_kind;
            List.iter visit body
        | Parse.Module { name = None; body; _ } -> List.iter visit body
        | Parse.Block (_, inner) -> List.iter visit inner
        | _ -> ()
      in
      List.iter visit declarations;
      Json.array (List.rev !pending)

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
  match Workspace.syntax document with
  | Error error when error.kind = Check.Resource -> Wire.resource ()
  | Error _ -> Json.array []
  | Ok syntax ->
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
      Json.array (List.rev !links)

let max_folding_ranges = 1024

let folding_ranges ~limit document =
  if limit = 0 then Json.array []
  else
    match Workspace.syntax document with
    | Error error when error.kind = Check.Resource -> Wire.resource ()
    | Error _ -> Json.array []
    | Ok syntax ->
        let tokens = Parse.tokens syntax in
        let positions = Workspace.positions document in
        let remaining = ref limit in
        let previous_start = ref (-1) in
        let ranges = ref [] in
        let line token = Lex.line tokens token - 1 in
        let emit first last line_limit =
          if first <= last then
            let start_line = line first in
            let token = Lex.token tokens last in
            let position =
              Index.position positions ~offset:(token.#start + token.#length - 1)
            in
            let end_line = min line_limit position.#line in
            if start_line < end_line && start_line > !previous_start then (
              decr remaining;
              previous_start := start_line;
              ranges :=
                Wire.object_
                  [
                    ("startLine", Json.int start_line);
                    ("endLine", Json.int end_line);
                  ]
                :: !ranges)
        in
        let rec visit last line_limit (declarations : Parse.declaration list) =
          match declarations with
          | declaration :: rest when !remaining > 0 ->
              let first = declaration.token in
              let stop, stop_line =
                match rest with
                | next :: _ ->
                    (* Whole-line folds leave a following sibling's line visible. *)
                    ( last_significant tokens first (next.token - 1),
                      min line_limit (line next.token - 1) )
                | [] -> (last, line_limit)
              in
              (match children declaration with
              | [] -> ()
              | body ->
                  emit first stop stop_line;
                  visit stop stop_line body);
              visit last line_limit rest
          | _ -> ()
        in
        visit
          (last_significant tokens 0 (Lex.count tokens - 1))
          max_int
          (Parse.declarations syntax);
        Json.array (List.rev !ranges)

(* Construct each selection outside in. The array below sorts references to
   these cursors, leaving the request order and repeated positions intact. *)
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

(* Traverse only syntax containing a requested position. Declaration bounds
   follow the same sibling and trivia rules as folding. Expressions already
   carry inclusive token intervals. *)
let select_syntax document syntax cursors =
  let tokens = Parse.tokens syntax in
  let sorted = Array.of_list cursors in
  Array.sort (fun left right -> Int.compare left.offset right.offset) sorted;
  let count = Array.length sorted in
  let last_cursor = sorted.(count - 1).offset in
  let remaining = ref max_syntax_visits in
  let visit () =
    if !remaining = 0 then Wire.resource ();
    decr remaining
  in
  let select first last =
    visit ();
    let start = (Lex.token tokens first).#start in
    let final = Lex.token tokens last in
    let stop = final.#start + final.#length in
    let index = lower_bound count (fun i -> sorted.(i).offset < start) in
    let rec apply i =
      if i < count && sorted.(i).offset < stop then (
        narrow document sorted.(i) start stop;
        apply (i + 1))
      else i > index
    in
    apply index
  in
  let rec expression (expr : Parse.expr) =
    if select expr.first expr.last then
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
          List.iter binding params;
          expression body
      | Parse.Record_expr fields | Parse.Record_from_modules (fields, _) ->
          List.iter field fields
      | Parse.Record_update (base, fields) ->
          expression base;
          List.iter field fields
      | _ -> ()
  and field (_, value) = expression value
  and binding (param : Parse.binding) =
    visit ();
    Option.iter expression param.pattern;
    Option.iter expression param.type_;
    Option.iter expression param.tactic
  in
  let rec declarations last (items : Parse.declaration list) =
    match items with
    | [] -> ()
    | item :: _ when (Lex.token tokens item.token).#start > last_cursor -> ()
    | item :: rest ->
        let stop =
          match rest with
          | [] -> last
          | next :: _ -> last_significant tokens item.token (next.token - 1)
        in
        if item.token <= stop && select item.token stop then (
          (match item.decl with
          | Parse.Signature { type_; _ } -> expression type_
          | Parse.Clause clause ->
              expression clause.lhs;
              List.iter expression clause.with_patterns;
              List.iter expression clause.rewrites;
              Option.iter expression clause.rhs
          | Parse.Data { params; signature; _ }
          | Parse.Record { params; signature; _ } ->
              List.iter binding params;
              Option.iter expression signature
          | Parse.Module { params; _ } -> List.iter binding params
          | Parse.Module_alias { target; _ } -> expression target
          | Parse.Import { name; arguments; _ }
          | Parse.Open { name; arguments; _ } ->
              expression name;
              List.iter expression arguments
          | Parse.Pattern_synonym { body; _ } -> expression body
          | Parse.Unquote { value; _ } -> expression value
          | _ -> ());
          declarations stop (children item));
        declarations last rest
  in
  declarations
    (last_significant tokens 0 (Lex.count tokens - 1))
    (Parse.declarations syntax)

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
    let tokens = Workspace.tokens document in
    let finish cursor =
      let point () = narrow document cursor cursor.offset cursor.offset in
      (match tokens with
      | Error error when error.kind = Check.Resource -> Wire.resource ()
      | Error _ -> point ()
      | Ok tokens -> (
          let index =
            lower_bound (Lex.count tokens) (fun i ->
                let token = Lex.token tokens i in
                token.#start + token.#length <= cursor.offset)
          in
          let token = Lex.token tokens index in
          match token.#kind with
          | Lex.Whitespace | Lex.Newline | Lex.Bom | Lex.End -> point ()
          | _ ->
              narrow document cursor token.#start (token.#start + token.#length)
          ));
      cursor.result
    in
    Json.array (List.map finish cursors)
