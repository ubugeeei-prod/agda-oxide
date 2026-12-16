module Fixture = Lsp_fixture_test

let describe, require, equal_int, equal_string =
  Test.(describe, require, equal_int, equal_string)

let same, fail, assert_eq = Test.(same, fail, assert_eq)

let object_, field, int_field, messages =
  Fixture.(object_, field, int_field, messages)

let render_messages, only, result, error_code =
  Fixture.(render_messages, only, result, error_code)

let call, notify, initialize, uri = Fixture.(call, notify, initialize, uri)

let valid, goal, open_document, change =
  Fixture.(valid, goal, open_document, change)

let replace, edit, document_params, format_params =
  Fixture.(replace, edit, document_params, format_params)

let () =
  describe "lsp" @@ fun it ->
  it "should advertise only implemented lifecycle and capabilities" (fun () ->
      let session = Lsp.create () in
      equal_int ~expected:(-32002)
        (error_code (call session "shutdown" (object_ [])));
      assert_eq ~show:render_messages ~expected:[]
        (messages (open_document session valid));
      let capabilities = field (result (initialize session)) "capabilities" in
      equal_string ~expected:"\"utf-16\""
        (Json.render (field capabilities "positionEncoding"));
      equal_int ~expected:2
        (int_field (field capabilities "textDocumentSync") "change");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "documentRangeFormattingProvider");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "hoverProvider");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "definitionProvider");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "documentHighlightProvider");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "foldingRangeProvider");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member capabilities "selectionRangeProvider");
      assert_eq
        ~expected:(Some (object_ [ ("resolveProvider", Json.bool false) ]))
        (Json.member capabilities "documentLinkProvider");
      assert_eq
        ~expected:(Some (object_ [ ("resolveProvider", Json.bool false) ]))
        (Json.member capabilities "completionProvider");
      equal_int ~expected:(-32600) (error_code (initialize session));
      assert_eq ~show:Json.render ~expected:Json.null
        (result (call session "shutdown" (object_ [])));
      let exit = notify session "exit" (object_ []) in
      assert_eq ~expected:(Some 0) exit.exit_code;
      let premature = notify (Lsp.create ()) "exit" (object_ []) in
      assert_eq ~expected:(Some 1) premature.exit_code);
  it "should ignore every input after exit and retain the original status"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (call session "shutdown" (object_ []));
      let stopped (step : Lsp.step) =
        assert_eq ~expected:(Some 0) step.exit_code;
        assert_eq ~expected:[] step.messages
      in
      stopped (notify session "exit" (object_ []));
      stopped (notify session "exit" (object_ []));
      stopped (initialize session);
      stopped (Lsp.handle session Json.null);
      stopped (Lsp.receive session "{");
      equal_int ~expected:0
        (Lsp.run session
           ~next:(fun () -> fail "exited session read from transport")
           ~send:(fun _ -> fail "exited session wrote to transport")));
  it "should retain UTF-16 origins and signed versions in diagnostics"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let published =
        only (open_document session ~version:(-1) "😀 : Set\n😀 = Set\n")
      in
      equal_string ~expected:"\"textDocument/publishDiagnostics\""
        (Json.render (field published "method"));
      let parameters = field published "params" in
      equal_int ~expected:(-1) (int_field parameters "version");
      let diagnostics =
        match field parameters "diagnostics" with
        | Json.Array values -> values
        | _ -> fail "missing diagnostics"
      in
      let diagnostic = List.hd diagnostics in
      let first = field (field diagnostic "range") "start" in
      equal_int ~expected:1 (int_field first "line");
      equal_int ~expected:5 (int_field first "character");
      equal_int ~expected:1 (int_field diagnostic "severity"));
  it "should apply UTF-16 changes in order and publish only the final version"
    (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore
        (open_document session "-- 😀abc\r\nvalue : Set₁\r\nvalue = Set\r\n");
      let published =
        only
          (change session 2
             [ edit (0, 5) (0, 5) "\r\n-- "; edit (2, 11) (2, 99) "" ])
      in
      let parameters = field published "params" in
      equal_int ~expected:2 (int_field parameters "version");
      let document = Option.get (Workspace.find workspace ~uri) in
      equal_string ~expected:"-- 😀\r\n-- abc\r\nvalue : Set\r\nvalue = Set\r\n"
        (Source.bytes (Workspace.source document));
      equal_int ~expected:2 (Workspace.statistics document).checks;
      (match field parameters "diagnostics" with
      | Json.Array [ diagnostic ] ->
          equal_int ~expected:1 (int_field diagnostic "severity")
      | _ -> fail "expected a diagnostic for the final type");
      let replacement = object_ [ ("text", Json.string valid) ] in
      let published =
        only (change session 3 [ replacement; edit (1, 9) (1, 10) "?" ])
      in
      equal_int ~expected:3 (int_field (field published "params") "version");
      equal_string ~expected:goal (Source.bytes (Workspace.source document)));
  it "should reject an entire batch if a range splits a UTF-16 scalar"
    (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore (open_document session ("-- 😀\n" ^ valid));
      let rejected =
        change session 2 [ edit (0, 5) (0, 5) "x"; edit (0, 4) (0, 5) "" ]
      in
      assert_eq ~show:render_messages
        ~expected:
          [
            Wire.log "invalid UTF-16 edit position; reopen the document";
            Wire.publish ~uri [];
          ]
        (messages rejected);
      assert_eq ~expected:None (Workspace.find workspace ~uri));
  it "should fail checks with goals and ignore older versions" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore (open_document session valid);
      let published = only (replace session 2 goal) in
      equal_int ~expected:2 (int_field (field published "params") "version");
      let document = Option.get (Workspace.find workspace ~uri) in
      require
        (Result.is_error (Workspace.check document))
        "returned stale semantic success";
      let ignored = only (replace session 1 valid) in
      assert_eq ~expected:None (Json.member ignored "id");
      equal_int ~expected:2 (Workspace.version document);
      equal_string ~expected:goal (Source.bytes (Workspace.source document)));
  it
    "should clear diagnostics and token classes when a rejected edit closes a \
     document" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      let opened = field (only (open_document session goal)) "params" in
      require
        (field opened "diagnostics" <> Json.array [])
        "expected diagnostics before the edit";
      let tokens session =
        result (call session "textDocument/semanticTokens/full" document_params)
      in
      ignore (tokens session);
      let bad = [ edit (41, 0) (41, 0) "" ] in
      assert_eq ~show:render_messages
        ~expected:[ Wire.log "stale document version ignored" ]
        (messages (change session 1 bad));
      assert_eq ~show:render_messages
        ~expected:
          [
            Wire.log "invalid UTF-16 edit position; reopen the document";
            Wire.publish ~uri [];
          ]
        (messages (change session 2 bad));
      assert_eq ~expected:None (Workspace.find workspace ~uri);
      equal_int ~expected:(-32602)
        (error_code (call session "textDocument/formatting" format_params));
      let unparsed = goal ^ "bad :\n" in
      let fresh = Lsp.create () in
      ignore (initialize fresh);
      ignore (open_document fresh unparsed);
      ignore (open_document session unparsed);
      assert_eq ~show:Json.render ~expected:(tokens fresh) (tokens session);
      let close =
        only (notify session "textDocument/didClose" document_params)
      in
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (field (field close "params") "diagnostics");
      let bounded = Workspace.create ~max_source_bytes:4 () in
      let session = Lsp.create ~workspace:bounded () in
      ignore (initialize session);
      ignore (open_document session "");
      ignore (replace session 2 valid);
      assert_eq ~expected:None (Workspace.find bounded ~uri);
      ignore (open_document session "-- x");
      ignore (change session 2 [ edit (0, 4) (0, 4) "x" ]);
      assert_eq ~expected:None (Workspace.find bounded ~uri));
  it "should recover from protocol errors without notification replies"
    (fun () ->
      let session = Lsp.create () in
      equal_int ~expected:(-32700) (error_code (Lsp.receive session "{"));
      ignore (initialize session);
      equal_int ~expected:(-32601)
        (error_code (call session "unknown" (object_ [])));
      assert_eq ~show:render_messages ~expected:[]
        (messages (notify session "unknown" (object_ [])));
      equal_int ~expected:(-32600)
        (error_code
           (Lsp.receive session
              "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"x\",\"method\":\"y\"}"));
      equal_int ~expected:(-32600)
        (error_code (call session "textDocument/didOpen" (object_ []))));
  it "should recover from malformed JSON and encode its error response"
    (fun () ->
      let session = Lsp.create () in
      let bad = Lsp.receive session "{" in
      equal_int ~expected:(-32700) (error_code bad);
      (match bad.messages with
      | [ message ] ->
          assert_eq ~show:Json.render ~expected:message
            (Json.parse (Lsp.encode message))
      | _ -> Test.fail "expected one error response");
      ignore (initialize session);
      let closed = call session "shutdown" (object_ []) in
      equal_int ~expected:1 (List.length (messages closed));
      let exited = notify session "exit" (object_ []) in
      assert_eq ~expected:(Some 0) exited.exit_code);
  it "should accept a request whose parameters are null" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let reply =
        Lsp.receive session
          "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}"
      in
      equal_string ~expected:"{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":null}"
        (Json.render (only reply));
      let exited = notify session "exit" (object_ []) in
      assert_eq ~expected:(Some 0) exited.exit_code);
  it "should drive a session over message bodies and stop reading on exit"
    (fun () ->
      let pending =
        ref
          [
            "{";
            "{\"jsonrpc\":\"2.0\",\"id\":\"λ\",\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}";
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\"}";
            "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}";
            "unread";
          ]
      in
      let next () =
        match !pending with
        | [] -> None
        | message :: rest ->
            pending := rest;
            Some message
      in
      let sent = ref [] in
      let send body = sent := Json.parse body :: !sent in
      equal_int ~expected:0 (Lsp.run (Lsp.create ()) ~next ~send);
      assert_eq ~expected:[ "unread" ] !pending;
      match List.rev !sent with
      | [ bad; initialized; closed ] ->
          equal_int ~expected:(-32700) (int_field (field bad "error") "code");
          assert_eq ~show:Json.render ~expected:(Json.string "λ")
            (field initialized "id");
          assert_eq ~show:Json.render ~expected:Json.null
            (field closed "result")
      | _ -> fail "expected three encoded replies");
  it "should publish only the last valid snapshot of a full-text batch"
    (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore (open_document session valid);
      let document = Option.get (Workspace.find workspace ~uri) in
      let checked = Result.get_ok (Workspace.check document) in
      ignore
        (change session 2
           [
             object_ [ ("text", Json.string goal) ];
             object_ [ ("text", Json.string valid) ];
           ]);
      same checked (Result.get_ok (Workspace.check document));
      equal_int ~expected:1 (Workspace.statistics document).scans;
      ignore (change session 3 []);
      equal_int ~expected:3 (Workspace.version document);
      same checked (Result.get_ok (Workspace.check document));
      ignore
        (change session 4
           [
             object_ [ ("text", Json.string goal) ];
             object_ [ ("text", Json.string valid); ("range", object_ []) ];
           ]);
      assert_eq ~expected:None (Workspace.find workspace ~uri));
  it "should reject invalid initialization capabilities and allow retry"
    (fun () ->
      let session = Lsp.create () in
      let capabilities =
        object_
          [
            ( "workspace",
              object_
                [
                  ( "workspaceEdit",
                    object_ [ ("documentChanges", Json.string "true") ] );
                ] );
          ]
      in
      equal_int ~expected:(-32602)
        (error_code
           (call session "initialize"
              (object_ [ ("capabilities", capabilities) ])));
      ignore (result (initialize session)));
  it "should wait for a valid response to watched-file registration" (fun () ->
      let session = Lsp.create () in
      let read _ ~limit:_ = fail "unexpected file read" in
      let files = { Lsp.includes = []; read; libraries = None } in
      let receive body = Lsp.receive ~files session body in
      ignore
        (result
           (receive
              {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"workspace":{"didChangeWatchedFiles":{"dynamicRegistration":true}}}}}|}));
      let registration =
        only (receive {|{"jsonrpc":"2.0","method":"initialized"}|})
      in
      assert_eq
        ~expected:(Json.string "client/registerCapability")
        (field registration "method");
      equal_int ~expected:(-32600)
        (error_code
           (receive {|{"jsonrpc":"1.0","id":"agx-watch-imports","result":null}|}));
      equal_int ~expected:(-32601)
        (error_code
           (receive
              {|{"jsonrpc":"2.0","id":"agx-watch-imports","method":"unknown"}|}));
      equal_int ~expected:(-32600)
        (error_code
           (receive {|{"jsonrpc":"2.0","id":"agx-watch-imports","result":true}|}));
      let reply =
        {|{"jsonrpc":"2.0","id":"agx-watch-imports","result":null}|}
      in
      assert_eq ~expected:[] (messages (receive reply));
      equal_int ~expected:(-32600) (error_code (receive reply)));
  it "should reject invalid IDs without discarding the active session"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      List.iter
        (fun id ->
          let step =
            Lsp.handle session
              (object_
                 [
                   ("jsonrpc", Json.string "2.0");
                   ("id", id);
                   ("method", Json.string "shutdown");
                 ])
          in
          equal_int ~expected:(-32600) (error_code step))
        [
          Json.bool true;
          Json.null;
          Json.parse "1.5";
          Json.int (-2147483649);
          Json.int 2147483648;
        ];
      assert_eq ~show:Json.render ~expected:Json.null
        (result (call session "shutdown" (object_ []))));
  it "should reject closed documents and silence lifecycle notifications"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      List.iter
        (fun method_ ->
          assert_eq ~show:render_messages ~expected:[]
            (messages (notify session method_ (object_ []))))
        [
          "initialized";
          "$/setTrace";
          "$/cancelRequest";
          "textDocument/documentSymbol";
          "textDocument/documentLink";
          "textDocument/selectionRange";
          "textDocument/semanticTokens/range";
          "textDocument/codeAction";
        ];
      ignore (open_document session valid);
      let duplicate = only (open_document session goal) in
      equal_string ~expected:"\"window/logMessage\""
        (Json.render (field duplicate "method"));
      ignore (notify session "textDocument/didClose" document_params);
      equal_int ~expected:(-32602)
        (error_code (call session "textDocument/formatting" format_params));
      equal_int ~expected:(-32601)
        (error_code (call session "textDocument/codeAction" document_params));
      ignore (call session "shutdown" (object_ []));
      assert_eq ~show:render_messages ~expected:[]
        (messages (open_document session valid));
      equal_int ~expected:(-32600)
        (error_code (call session "textDocument/formatting" format_params)));
  it "should report malformed and over-budget messages without exiting"
    (fun () ->
      let session = Lsp.create () in
      equal_int ~expected:(-32700) (error_code (Lsp.receive session "{"));
      let depth = 4096 in
      let deep = String.make depth '[' ^ "0" ^ String.make depth ']' in
      equal_int ~expected:(-32001) (error_code (Lsp.receive session deep));
      ignore (result (initialize session));
      ignore (call session "shutdown" (object_ []));
      ignore (notify session "exit" (object_ []));
      let ignored = Lsp.receive session deep in
      assert_eq ~show:render_messages ~expected:[] (messages ignored);
      assert_eq ~expected:(Some 0) ignored.exit_code);
  it "should snapshot handler failures as log messages and error responses"
    (fun () ->
      let workspace = Workspace.create ~max_documents:1 () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      let open_uri uri =
        notify session "textDocument/didOpen"
          (object_
             [
               ( "textDocument",
                 object_
                   [
                     ("uri", Json.string uri);
                     ("languageId", Json.string "agda");
                     ("version", Json.int 1);
                     ("text", Json.string valid);
                   ] );
             ])
      in
      let transcript = Buffer.create 1024 in
      let record label (step : Lsp.step) =
        Printf.bprintf transcript "> %s\n" label;
        List.iter
          (fun message ->
            Printf.bprintf transcript "%s\n" (Json.render message))
          step.messages
      in
      record "duplicate field"
        (Lsp.receive session
           {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///a.agda","uri":"file:///b.agda","languageId":"agda","version":1,"text":""}}}|});
      record "empty uri" (open_uri "");
      record "first document" (open_uri uri);
      record "document limit" (open_uri "file:///other.agda");
      record "already open" (open_uri uri);
      record "stale version" (replace session 1 valid);
      record "notification with an id" (call session "initialized" (object_ []));
      record "unknown method"
        (call session "textDocument/typeDefinition" document_params);
      Snap.check ~file:".snap/failures.snap"
        ~path:"agda-oxide/lsp/.snap/failures.snap"
        (Buffer.contents transcript))
