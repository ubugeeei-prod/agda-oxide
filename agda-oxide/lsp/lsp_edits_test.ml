module Fixture = Lsp_fixture_test

let describe, require, equal_int, fail =
  Test.(describe, require, equal_int, fail)

let assert_eq = Test.assert_eq

let object_, field, int_field, result =
  Fixture.(object_, field, int_field, result)

let error_code, call, notify, initialize =
  Fixture.(error_code, call, notify, initialize)

let uri, identifier, goal, open_document =
  Fixture.(uri, identifier, goal, open_document)

let replace, range, document_params, format_fields =
  Fixture.(replace, range, document_params, format_fields)

let format_params = Fixture.format_params

let () =
  describe "lsp edits" @@ fun it ->
  let range_format session first last =
    call session "textDocument/rangeFormatting"
      (object_ (("range", range first last) :: format_fields))
  in
  it "should return only complete formatting edits inside a UTF-16 selection"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "😀 : Set₁  \r\n😀 = Set\t \r\n");
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [
               object_
                 [
                   ("range", range (0, 9) (0, 11)); ("newText", Json.string "");
                 ];
             ])
        (result (range_format session (0, 0) (0, 99)));
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (result (range_format session (0, 10) (1, 0))));
  it "should insert a final newline only for a nonempty selection reaching EOF"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "x : Set₁\nx = Set");
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (result (range_format session (1, 0) (1, 6)));
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (result (range_format session (1, 7) (1, 99)));
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [
               object_
                 [
                   ("range", range (1, 7) (1, 7)); ("newText", Json.string "\n");
                 ];
             ])
        (result (range_format session (1, 0) (1, 7))));
  it "should reject malformed formatting selections" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "😀 : Set₁\n😀 = Set\n");
      equal_int ~expected:(-32602)
        (error_code (range_format session (0, 1) (0, 3)));
      equal_int ~expected:(-32602)
        (error_code (range_format session (1, 0) (0, 0)));
      equal_int ~expected:(-32602)
        (error_code (range_format session (0, 0) (3, 0))));
  let proof_capabilities =
    object_
      [
        ( "workspace",
          object_
            [
              ("workspaceEdit", object_ [ ("documentChanges", Json.bool true) ]);
            ] );
        ( "textDocument",
          object_
            [
              ( "codeAction",
                object_
                  [
                    ( "codeActionLiteralSupport",
                      object_
                        [
                          ( "codeActionKind",
                            object_
                              [
                                ( "valueSet",
                                  Json.array [ Json.string "quickfix" ] );
                              ] );
                        ] );
                  ] );
            ] );
      ]
  in
  let initialize_proofs ?id session =
    call ?id session "initialize"
      (object_ [ ("capabilities", proof_capabilities) ])
  in
  let action_params ?(only = [ "quickfix" ]) ?(line = 1) first last =
    object_
      [
        ("textDocument", identifier);
        ("range", range (line, first) (line, last));
        ( "context",
          object_
            [
              ("diagnostics", Json.array []);
              ("only", Json.array (List.map Json.string only));
            ] );
      ]
  in
  it "should capture diagnostics and checked edits across an editor session"
    (fun () ->
      let session = Lsp.create () in
      let transcript = Buffer.create 2048 in
      let indent depth = String.make (2 * depth) ' ' in
      let rec render depth value =
        let compact = Json.render value in
        if String.length compact <= 48 then compact
        else
          match value with
          | Json.Object fields ->
              let field (name, value) =
                Json.render (Json.string name) ^ ": " ^ render (depth + 1) value
              in
              block depth "{" "}" (List.map field fields)
          | Json.Array values ->
              block depth "[" "]" (List.map (render (depth + 1)) values)
          | _ -> compact
      and block depth first last lines =
        let margin = "\n" ^ indent (depth + 1) in
        first ^ margin
        ^ String.concat ("," ^ margin) lines
        ^ "\n" ^ indent depth ^ last
      in
      let record method_ (step : Lsp.step) =
        if Buffer.length transcript > 0 then Buffer.add_char transcript '\n';
        Printf.bprintf transcript "> %s\n" method_;
        List.iter
          (fun message ->
            let wire = Json.parse (Lsp.encode message) in
            Printf.bprintf transcript "%s\n" (render 0 wire))
          step.messages
      in
      record "initialize" (initialize_proofs ~id:1 session);
      record "textDocument/didOpen"
        (open_document session "id : (A : Set) → A → A\nid A 😀 = ?  \n");
      record "textDocument/formatting"
        (call ~id:2 session "textDocument/formatting" format_params);
      (* The binder name is one scalar and two UTF-16 code units. *)
      record "textDocument/codeAction"
        (call ~id:3 session "textDocument/codeAction" (action_params 10 11));
      record "textDocument/didChange"
        (replace session 2 "id : (A : Set) → A → A\nid A 😀 = 😀\n");
      record "textDocument/didClose"
        (notify session "textDocument/didClose" document_params);
      let file = ".snap/editor_session.snap" in
      Snap.check ~file ~path:("agda-oxide/lsp/" ^ file)
        (Buffer.contents transcript));
  it "should reuse queries for proof actions and check them again as source"
    (fun () ->
      (* Single-goal fills follow the document's proof action. *)
      let edits_from_action value =
        match value with
        | Json.Array (action :: _) -> (
            match field (field action "edit") "documentChanges" with
            | Json.Array [ document ] -> document
            | _ -> fail "missing versioned document edit")
        | _ -> fail "expected one checked proof action"
      in
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      let capabilities =
        field (result (initialize_proofs session)) "capabilities"
      in
      assert_eq ~show:Json.render ~expected:(Json.bool true)
        (field capabilities "codeActionProvider");
      ignore (open_document session goal);
      let action =
        result (call session "textDocument/codeAction" (action_params 9 9))
      in
      let edit = edits_from_action action in
      equal_int ~expected:1 (int_field (field edit "textDocument") "version");
      let document = Option.get (Workspace.find workspace ~uri) in
      let index = Workspace.positions document in
      let replacement =
        match field edit "edits" with
        | Json.Array [ edit ] ->
            let range = field edit "range" in
            let offset name =
              let point = field range name in
              Index.byte_offset index ~line:(int_field point "line")
                ~character:(int_field point "character")
            in
            let start = offset "start" in
            let finish = offset "end" in
            let inserted =
              match field edit "newText" with
              | Json.String value -> value
              | _ -> fail "missing proof text"
            in
            Result.get_ok
              (Source.replace
                 (Workspace.source document)
                 ~start ~removed:(finish - start) ~inserted)
        | _ -> fail "expected one goal edit"
      in
      require
        (Result.is_ok (Check.run replacement))
        "returned proof edit does not check as source";
      ignore (replace session 2 goal);
      let refreshed =
        edits_from_action
          (result (call session "textDocument/codeAction" (action_params 9 9)))
      in
      equal_int ~expected:2
        (int_field (field refreshed "textDocument") "version");
      equal_int ~expected:1 (Workspace.statistics document).proofs;
      equal_int ~expected:1 (Workspace.statistics document).parses;
      ignore (replace session 3 (Source.bytes replacement));
      require
        (Result.is_ok (Workspace.check document))
        "accepted edit did not clear the goal");
  it "should resolve proof selections in UTF-16 before searching for proofs"
    (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize_proofs session);
      ignore (open_document session "id : (A : Set) → A → A\r\nid A 😀 = ?\r\n");
      let document = Option.get (Workspace.find workspace ~uri) in
      let actions params = call session "textDocument/codeAction" params in
      List.iter
        (fun params ->
          equal_int ~expected:(-32602) (error_code (actions params)))
        [
          action_params 6 11;
          action_params 0 6;
          action_params ~line:3 0 0;
          action_params 99 98;
        ];
      equal_int ~expected:0 (Workspace.statistics document).proofs;
      let expected = result (actions (action_params 10 11)) in
      (match expected with
      | Json.Array (_ :: _) -> ()
      | _ -> fail "expected quick fixes for the goal");
      List.iter
        (fun params ->
          assert_eq ~show:Json.render ~expected (result (actions params)))
        [ action_params 11 11; action_params 99 99; action_params 11 99 ];
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (result (actions (action_params 0 10))));
  it "should respect capabilities, ranges, and failure in proof actions"
    (fun () ->
      let plain = Lsp.create () in
      ignore (initialize plain);
      equal_int ~expected:(-32601)
        (error_code (call plain "textDocument/codeAction" (action_params 9 9)));
      let session = Lsp.create () in
      ignore (initialize_proofs session);
      ignore (open_document session goal);
      List.iter
        (fun parameters ->
          assert_eq ~show:Json.render ~expected:(Json.array [])
            (result (call session "textDocument/codeAction" parameters)))
        [
          action_params 0 8;
          action_params 0 9;
          action_params ~only:[ "source" ] 9 9;
        ];
      equal_int ~expected:(-32602)
        (error_code
           (call session "textDocument/codeAction" (action_params 10 9)));
      ignore (replace session 2 "bad : (A : Set) → A\nbad = ?\n");
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (result (call session "textDocument/codeAction" (action_params 6 7))));
  it "should distinguish resource failures from absent proof actions" (fun () ->
      let workspace = Workspace.create ~max_steps:0 () in
      let session = Lsp.create ~workspace () in
      ignore (initialize_proofs session);
      ignore (open_document session goal);
      equal_int ~expected:(-32001)
        (error_code
           (call session "textDocument/codeAction" (action_params 9 9)));
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           (String.concat "" (List.init 4097 (fun _ -> " \n"))));
      equal_int ~expected:(-32001)
        (error_code (call session "textDocument/formatting" format_params)))
