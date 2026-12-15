(* The flat outline of a document: one symbol per declared name, in source
   order. *)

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
        let rec last_significant first last =
          if last < first || not (Lex.is_trivia (Lex.kind tokens last)) then
            last
          else last_significant first (last - 1)
        in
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
        let children (declaration : Parse.declaration) =
          match declaration.decl with
          | Parse.Module { body; _ } | Parse.Block (_, body) -> body
          | Parse.Data { constructors = Some body; _ }
          | Parse.Record { body = Some body; _ }
          | Parse.Clause
              {
                where_ =
                  Some (Parse.Local_where body | Parse.Named_where { body; _ });
                _;
              } ->
              body
          | _ -> []
        in
        let rec visit last line_limit (declarations : Parse.declaration list) =
          match declarations with
          | declaration :: rest when !remaining > 0 ->
              let first = declaration.token in
              let stop, stop_line =
                match rest with
                | next :: _ ->
                    (* Whole-line folds leave a following sibling's line visible. *)
                    ( last_significant first (next.token - 1),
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
          (last_significant 0 (Lex.count tokens - 1))
          max_int
          (Parse.declarations syntax);
        Json.array (List.rev !ranges)
