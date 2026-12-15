let describe, require, equal_int = Test.(describe, require, equal_int)

let equal_string, same, fail, assert_eq =
  Test.(equal_string, same, fail, assert_eq)

let () =
  describe "lsp" @@ fun it ->
  let object_ = Json.object_ in
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let messages (step : Lsp.step) = step.messages in
  let render_messages values =
    String.concat "\n" (List.map Json.render values)
  in
  let only step =
    match messages step with
    | [ value ] -> value
    | _ -> fail "expected one protocol message"
  in
  let result step = field (only step) "result" in
  let error_code step = int_field (field (only step) "error") "code" in
  let call ?(id = 7) session method_ params =
    Lsp.handle session
      (object_
         [
           ("jsonrpc", Json.string "2.0");
           ("id", Json.int id);
           ("method", Json.string method_);
           ("params", params);
         ])
  in
  let notify session method_ params =
    Lsp.handle session (Json_rpc.notification ~method_ params)
  in
  let initialize session =
    call session "initialize" (object_ [ ("capabilities", object_ []) ])
  in
  let uri = "file:///identity.agda" in
  let identifier = object_ [ ("uri", Json.string uri) ] in
  let valid = "id : (A : Set) → A → A\nid A x = x\n" in
  let goal = "id : (A : Set) → A → A\nid A x = ?\n" in
  let open_document session ?(version = 1) text =
    notify session "textDocument/didOpen"
      (object_
         [
           ( "textDocument",
             object_
               [
                 ("uri", Json.string uri);
                 ("languageId", Json.string "agda");
                 ("version", Json.int version);
                 ("text", Json.string text);
               ] );
         ])
  in
  let change session version changes =
    notify session "textDocument/didChange"
      (object_
         [
           ( "textDocument",
             object_ [ ("uri", Json.string uri); ("version", Json.int version) ]
           );
           ("contentChanges", Json.array changes);
         ])
  in
  let replace session version text =
    change session version [ object_ [ ("text", Json.string text) ] ]
  in
  let range first last =
    let position (line, character) =
      object_ [ ("line", Json.int line); ("character", Json.int character) ]
    in
    object_ [ ("start", position first); ("end", position last) ]
  in
  let edit first last text =
    object_ [ ("range", range first last); ("text", Json.string text) ]
  in
  let document_params = object_ [ ("textDocument", identifier) ] in
  let format_fields =
    [
      ("textDocument", identifier);
      ( "options",
        object_ [ ("tabSize", Json.int 2); ("insertSpaces", Json.bool true) ] );
    ]
  in
  let format_params = object_ format_fields in
  let range_format session first last =
    call session "textDocument/rangeFormatting"
      (object_ (("range", range first last) :: format_fields))
  in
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
      assert_eq ~expected:None (Json.member capabilities "completionProvider");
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
  it "should share one query graph between fmt, symbols, and check" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore (open_document session (valid ^ "  "));
      let document = Option.get (Workspace.find workspace ~uri) in
      let checked = Result.get_ok (Workspace.check document) in
      (match result (call session "textDocument/formatting" format_params) with
      | Json.Array edits -> require (edits <> []) "lost formatting edits"
      | _ -> fail "expected formatting edits");
      (match
         result (call session "textDocument/documentSymbol" document_params)
       with
      | Json.Array [ symbol ] ->
          equal_string ~expected:"\"id\"" (Json.render (field symbol "name"))
      | _ -> fail "expected one document symbol");
      ignore (replace session 2 (valid ^ "  "));
      same checked (Result.get_ok (Workspace.check document));
      let counters = Workspace.statistics document in
      equal_int ~expected:1 counters.scans;
      equal_int ~expected:1 counters.parses;
      equal_int ~expected:1 counters.checks);
  it "should fold nested declarations without including a following sibling"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let text =
        String.concat "\r\n"
          [
            "module identity where";
            "";
            "  module 入れ子 where";
            "    private";
            "      x : Set₁";
            "      x = missing";
            "";
            "  y : Set₁";
            "  y = Set";
            "";
            "  -- Trailing comment outside the fold.";
            "";
          ]
      in
      ignore (open_document session text);
      let fold first last =
        object_ [ ("startLine", Json.int first); ("endLine", Json.int last) ]
      in
      let request () =
        result (call session "textDocument/foldingRange" document_params)
      in
      assert_eq ~show:Json.render
        ~expected:(Json.array [ fold 2 5; fold 3 5 ])
        (request ());
      ignore (replace session 2 "module identity where\n  x = (\n");
      assert_eq ~show:Json.render ~expected:(Json.array []) (request ());
      ignore (replace session 3 text);
      assert_eq ~show:Json.render
        ~expected:(Json.array [ fold 2 5; fold 3 5 ])
        (request ()));
  it "should respect a client's folding range limit" (fun () ->
      let session = Lsp.create () in
      let capability =
        object_
          [
            ( "textDocument",
              object_
                [ ("foldingRange", object_ [ ("rangeLimit", Json.int 1) ]) ] );
          ]
      in
      ignore
        (call session "initialize" (object_ [ ("capabilities", capability) ]));
      ignore
        (open_document session
           "module identity where\n\
           \  module Nested where\n\
           \    private\n\
           \      A : Set₁\n\
           \      A = Set\n");
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [ object_ [ ("startLine", Json.int 1); ("endLine", Json.int 4) ] ])
        (result (call session "textDocument/foldingRange" document_params)));
  it "should link only resolved imports and refresh them after edits" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let source =
        "import {- 😀 -} Agda.Builtin.Nat as N\r\nopen N\r\n-- import Ghost\r\n"
      in
      ignore (open_document session source);
      let links () = call session "textDocument/documentLink" document_params in
      let expected =
        Json.array
          [
            object_
              [
                ("range", range (0, 16) (0, 32));
                ("target", Json.string "agx-builtin:/Agda.Builtin.Nat.agda");
              ];
          ]
      in
      assert_eq ~show:Json.render ~expected (result (links ()));
      assert_eq ~expected:[]
        (messages
           (notify session "$/cancelRequest" (object_ [ ("id", Json.int 7) ])));
      assert_eq ~show:Json.render ~expected (result (links ()));
      ignore (change session 2 [ edit (0, 16) (0, 32) "Missing" ]);
      assert_eq ~expected:(Json.array []) (result (links ()));
      ignore (replace session 3 "import (\n");
      assert_eq ~expected:(Json.array []) (result (links ()));
      ignore (replace session 4 source);
      assert_eq ~show:Json.render ~expected (result (links ()));
      ignore (change session 5 [ edit (0, 11) (0, 11) "x" ]);
      equal_int ~expected:(-32602) (error_code (links ())));
  it "should link nested imports in source order and omit qualified uses"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "module Main where\n\
            import Agda.Builtin.Nat as N\n\
            module Nested where\n\
           \  open import Agda.Builtin.Bool using (Bool)\n\
           \  open N\n\
           \  int : Set\n\
           \  int = N.Nat\n");
      let link line first last target =
        object_
          [
            ("range", range (line, first) (line, last));
            ("target", Json.string target);
          ]
      in
      let links () = call session "textDocument/documentLink" document_params in
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [
               link 1 7 23 "agx-builtin:/Agda.Builtin.Nat.agda";
               link 3 14 31 "agx-builtin:/Agda.Builtin.Bool.agda";
             ])
        (result (links ()));
      ignore
        (replace session 2 (String.concat "" (List.init 300 (fun _ -> "{- "))));
      equal_int ~expected:(-32001) (error_code (links ())));
  let selection session positions =
    call session "textDocument/selectionRange"
      (object_ [ ("textDocument", identifier); ("positions", positions) ])
  in
  let chains reply =
    let rec ranges value =
      field value "range"
      ::
      (match Json.member value "parent" with
      | None -> []
      | Some parent -> ranges parent)
    in
    match result reply with
    | Json.Array values -> List.map ranges values
    | _ -> fail "expected selection ranges"
  in
  it
    "should expand repeated UTF-16 cursors in request order from the same \
     syntax" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore
        (open_document session
           "module M where\r\n  𝔸 = suc (suc zero)\r\n  b = 𝔸\r\n-- 😀 tail\r\n");
      let document = Option.get (Workspace.find workspace ~uri) in
      let before = Workspace.statistics document in
      let positions =
        Json.array
          [
            Wire.point 1 17;
            Wire.point 1 2;
            Wire.point 1 17;
            Wire.point 3 5;
            Wire.point 4 99;
          ]
      in
      let whole = range (0, 0) (4, 0) in
      let clause = range (1, 2) (1, 21) in
      let zero =
        [
          range (1, 16) (1, 20);
          range (1, 12) (1, 20);
          range (1, 11) (1, 21);
          range (1, 7) (1, 21);
          clause;
          whole;
        ]
      in
      assert_eq
        ~show:(fun lists ->
          Json.render (Json.array (List.map Json.array lists)))
        ~expected:
          [
            zero;
            [ range (1, 2) (1, 4); clause; whole ];
            zero;
            [ range (3, 0) (3, 10); whole ];
            [ range (4, 0) (4, 0); whole ];
          ]
        (chains (selection session positions));
      assert_eq ~expected:before (Workspace.statistics document));
  it "should stop a nested selection before the next sibling declaration"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "module Main where\n\
           \  module M where\n\
           \    f : Set → (Set → Set)\n\
           \  x = Set\n");
      let whole = range (0, 0) (4, 0) in
      assert_eq
        ~expected:
          [
            [
              range (2, 15) (2, 18);
              range (2, 15) (2, 24);
              range (2, 14) (2, 25);
              range (2, 8) (2, 25);
              range (2, 4) (2, 25);
              range (1, 2) (2, 25);
              whole;
            ];
            [ range (3, 1) (3, 1); whole ];
          ]
        (chains
           (selection session (Json.array [ Wire.point 2 16; Wire.point 3 1 ]))));
  it "should drop stale expression ranges during a broken edit and recover"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "x : Set₁\nx = (Set)\n");
      let select () =
        chains (selection session (Json.array [ Wire.point 1 6 ]))
      in
      let name = range (1, 5) (1, 8) and whole = range (0, 0) (2, 0) in
      let parsed =
        [ [ name; range (1, 4) (1, 9); range (1, 0) (1, 9); whole ] ]
      in
      assert_eq ~expected:parsed (select ());
      ignore (change session 2 [ edit (1, 8) (1, 9) "" ]);
      assert_eq ~expected:[ [ name; whole ] ] (select ());
      ignore (change session 3 [ edit (1, 8) (1, 8) ")" ]);
      assert_eq ~expected:parsed (select ()));
  it
    "should reject invalid selection positions without returning a partial list"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "😀 : Set₁\n");
      let point = Wire.point 0 0 in
      assert_eq ~expected:[] (chains (selection session (Json.array [])));
      List.iter
        (fun positions ->
          equal_int ~expected:(-32602)
            (error_code (selection session positions)))
        [
          Json.null;
          Json.array [ point; Wire.point 0 1 ];
          Json.array [ Wire.point 2 0 ];
          Json.array [ Wire.point 0 (-1) ];
          Json.array [ object_ [] ];
        ];
      ignore (change session 2 [ edit (0, 1) (0, 1) "x" ]);
      equal_int ~expected:(-32602)
        (error_code (selection session (Json.array [ point ]))));
  it "should fit the largest selection reply and reject excess work" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let nested n =
        "x : " ^ String.make n '(' ^ "Set" ^ String.make n ')' ^ "\n"
      in
      let positions count =
        Json.array (List.init count (fun _ -> Wire.point 0 66))
      in
      ignore (open_document session (nested 61));
      let full = selection session (positions 64) in
      let ranges = chains full in
      equal_int ~expected:64 (List.length ranges);
      equal_int ~expected:64 (List.length (List.hd ranges));
      assert_eq ~expected:(only full) (Json.parse (Lsp.encode (only full)));
      let exhausted count =
        equal_int ~expected:(-32001)
          (error_code (selection session (positions count)))
      in
      exhausted 65;
      ignore (replace session 2 (nested 62));
      exhausted 1;
      ignore
        (replace session 3 (String.concat "" (List.init 300 (fun _ -> "{- "))));
      exhausted 1);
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
      let edits_from_action value =
        match value with
        | Json.Array [ action ] -> (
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
      | Json.Array [ _ ] -> ()
      | _ -> fail "expected one quick fix for the goal");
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
        (error_code (call session "textDocument/formatting" format_params)));
  it "should outline datatype and constructor symbols from source" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "data Nat : Set where\n  zero : Nat\n  suc : Nat → Nat\n");
      match
        result (call session "textDocument/documentSymbol" document_params)
      with
      | Json.Array symbols ->
          let actual =
            List.map
              (fun symbol ->
                (Json.render (field symbol "name"), int_field symbol "kind"))
              symbols
          in
          require
            (actual = [ ("\"Nat\"", 10); ("\"zero\"", 9); ("\"suc\"", 9) ])
            "datatype and constructor outlines lost source order or symbol \
             kinds"
      | _ -> fail "expected datatype outline symbols");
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
      let files = { Lsp.includes = []; read } in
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
        (call session "textDocument/completion" document_params);
      Snap.check ~file:".snap/failures.snap"
        ~path:"agda-oxide/lsp/.snap/failures.snap"
        (Buffer.contents transcript))

(* Every recheck of a warm session, which restores checked imports, must
   answer as a session that elaborates every import again. The disk and the
   open buffers change between the steps, so the warm session has to notice
   each change through its recorded inputs. *)
let () =
  describe "lsp editor imports" @@ fun it ->
  let object_ = Json.object_ in
  let base_path = "/p/Base.agda" and lib_path = "/p/Lib.agda" in
  let root_uri = "file:///p/Root.agda" and lib_uri = "file:///p/Lib.agda" in
  let base_text = "module Base where\ndata B : Set where\n  b₀ b₁ : B\n" in
  let lib_text =
    "module Lib where\n\
     open import Base public\n\
     -- | The other one.\n\
     flip : B → B\n\
     flip b₀ = b₁\n\
     flip b₁ = b₀\n"
  in
  let root ?(options = "{-# OPTIONS --no-sized-types #-}\n") body =
    options
    ^ "module Root where\n\
       open import Agda.Builtin.Nat\n\
       open import Lib\n\
       twice : B → B\n\
       twice x = flip (flip x)\n\
       count : Nat\n\
       count = suc zero\n" ^ body
  in
  let session ?(on_read = fun () -> ()) ~warm disk =
    let import_limits =
      if warm then Check.default_editor_limits
      else { Check.default_editor_limits with max_prefixes = 0 }
    in
    let workspace = Workspace.create ~import_limits () in
    let files =
      {
        Lsp.includes = [];
        read =
          (fun path ~limit:_ ->
            on_read ();
            Ok (Option.map Source.of_string (Hashtbl.find_opt disk path)));
      }
    in
    let session = Lsp.create ~workspace () in
    let handle value = (Lsp.handle ~files session value).messages in
    let call method_ params =
      handle
        (object_
           [
             ("jsonrpc", Json.string "2.0");
             ("id", Json.int 7);
             ("method", Json.string method_);
             ("params", params);
           ])
    in
    ignore (call "initialize" (object_ [ ("capabilities", object_ []) ]));
    (workspace, handle, call)
  in
  let item uri version text =
    object_
      [
        ( "textDocument",
          object_
            [
              ("uri", Json.string uri);
              ("languageId", Json.string "agda");
              ("version", Json.int version);
              ("text", Json.string text);
            ] );
      ]
  in
  let changed uri version text =
    object_
      [
        ( "textDocument",
          object_ [ ("uri", Json.string uri); ("version", Json.int version) ] );
        ("contentChanges", Json.array [ object_ [ ("text", Json.string text) ] ]);
      ]
  in
  let position line character =
    object_
      [
        ("textDocument", object_ [ ("uri", Json.string root_uri) ]);
        ( "position",
          object_ [ ("line", Json.int line); ("character", Json.int character) ]
        );
      ]
  in
  (* Check hovers, definitions, import links and semantic tokens together. *)
  let queries call =
    let document =
      object_ [ ("textDocument", object_ [ ("uri", Json.string root_uri) ]) ]
    in
    List.concat_map
      (fun (line, character) ->
        call "textDocument/hover" (position line character)
        @ call "textDocument/definition" (position line character))
      [ (2, 12); (3, 12); (4, 8); (5, 10); (5, 16); (7, 9) ]
    @ call "textDocument/documentLink" document
    @ call "textDocument/semanticTokens/full" document
  in
  let notification method_ params = Json_rpc.notification ~method_ params in
  it "should link a direct Unicode import without reading files again"
    (fun () ->
      let disk = Hashtbl.create 2 and reads = ref 0 in
      Hashtbl.replace disk base_path base_text;
      let text = "module 𝔸 where\nopen import Base public\n" in
      Hashtbl.replace disk "/p/𝔸.agda" text;
      let _, handle, call =
        session ~on_read:(fun () -> incr reads) ~warm:true disk
      in
      let open_file uri text =
        ignore (handle (notification "textDocument/didOpen" (item uri 1 text)))
      in
      open_file root_uri "module Root where\nopen import 𝔸\n";
      let document uri =
        object_ [ ("textDocument", object_ [ ("uri", Json.string uri) ]) ]
      in
      let expect target =
        let before = !reads in
        let expected =
          Json.array
            [
              object_
                [
                  ( "range",
                    object_
                      [ ("start", Wire.point 1 12); ("end", Wire.point 1 14) ]
                  );
                  ("target", Json.string target);
                ];
            ]
        in
        match call "textDocument/documentLink" (document root_uri) with
        | [ reply ] ->
            assert_eq ~show:Json.render ~expected
              (Option.get (Json.member reply "result"));
            equal_int ~expected:before !reads
        | _ -> fail "expected one document link reply"
      in
      let file = "file:///p/%F0%9D%94%B8.agda" in
      let overlay = "file://localhost/p/%F0%9D%94%B8.agda" in
      expect file;
      open_file overlay ("\r\n" ^ text);
      expect overlay;
      ignore (handle (notification "textDocument/didClose" (document overlay)));
      expect file);
  it "should return the open import's exact URI until it closes" (fun () ->
      let disk = Hashtbl.create 2 in
      Hashtbl.replace disk base_path base_text;
      Hashtbl.replace disk lib_path lib_text;
      let _, handle, call = session ~warm:true disk in
      let open_file uri text =
        ignore (handle (notification "textDocument/didOpen" (item uri 1 text)))
      in
      let expect_definition uri line =
        let range =
          object_ [ ("start", Wire.point line 0); ("end", Wire.point line 4) ]
        in
        let expected = object_ [ ("uri", Json.string uri); ("range", range) ] in
        match call "textDocument/definition" (position 5 10) with
        | [ reply ] ->
            assert_eq ~show:Json.render ~expected
              (Option.get (Json.member reply "result"))
        | _ -> fail "expected one definition reply"
      in
      open_file root_uri (root "");
      expect_definition lib_uri 3;
      let overlay = "file://localhost/p/%4Cib.agda" in
      open_file overlay ("\r\n" ^ lib_text);
      expect_definition overlay 4;
      ignore
        (handle
           (notification "textDocument/didClose"
              (object_
                 [ ("textDocument", object_ [ ("uri", Json.string overlay) ]) ])));
      expect_definition lib_uri 3);
  it "should answer warm rechecks as a cold session does" (fun () ->
      let disk = Hashtbl.create 4 in
      Hashtbl.replace disk base_path base_text;
      let warm_workspace, warm, warm_call = session ~warm:true disk in
      let _, cold, cold_call = session ~warm:false disk in
      let step label message =
        let render values = String.concat "\n" (List.map Json.render values) in
        let expected = cold message @ queries cold_call in
        let actual = warm message @ queries warm_call in
        if render expected <> render actual then
          Test.failf "%s:\nexpected\n%s\nactual\n%s" label (render expected)
            (render actual)
      in
      let statistics () =
        Check.editor_statistics (Workspace.imports warm_workspace)
      in
      step "open Lib"
        (notification "textDocument/didOpen" (item lib_uri 1 lib_text));
      step "open Root"
        (notification "textDocument/didOpen" (item root_uri 1 (root "")));
      step "edit Root"
        (notification "textDocument/didChange"
           (changed root_uri 2 (root "other : B\nother = twice b₀\n")));
      step "break Root"
        (notification "textDocument/didChange"
           (changed root_uri 3 (root "other : B\nother = count\n")));
      require ((statistics ()).hits >= 2) "the edits restored no imports";
      equal_int ~expected:0 (statistics ()).invalidations;
      step "edit the open import"
        (notification "textDocument/didChange"
           (changed lib_uri 2 (lib_text ^ "flop : B → B\nflop x = flip x\n")));
      equal_int ~expected:1 (statistics ()).invalidations;
      step "use the edited import"
        (notification "textDocument/didChange"
           (changed root_uri 4 (root "other : B\nother = flop b₁\n")));
      Hashtbl.replace disk base_path
        (base_text ^ "data C : Set where\n  c : C\n");
      step "change a transitive import on disk"
        (notification "workspace/didChangeWatchedFiles"
           (object_
              [
                ( "changes",
                  Json.array
                    [
                      object_
                        [
                          ("uri", Json.string "file:///p/Base.agda");
                          ("type", Json.int 2);
                        ];
                    ] );
              ]));
      (* Both prefixes read Base: Lib's own and the root's. *)
      equal_int ~expected:3 (statistics ()).invalidations;
      let captures = (statistics ()).captures in
      step "change the root's options"
        (notification "textDocument/didChange"
           (changed root_uri 5
              (root ~options:"{-# OPTIONS --no-guardedness #-}\n"
                 "other : B\nother = flop b₁\n")));
      equal_int ~expected:(captures + 1) (statistics ()).captures;
      step "refuse an import under the root's options"
        (notification "textDocument/didChange"
           (changed root_uri 6
              (root ~options:"{-# OPTIONS --safe --without-K #-}\n"
                 "other : B\nother = flop b₁\n")));
      step "close the open import"
        (notification "textDocument/didClose"
           (object_
              [ ("textDocument", object_ [ ("uri", Json.string lib_uri) ]) ]));
      step "check without the open import"
        (notification "textDocument/didChange"
           (changed root_uri 7 (root "other : B\nother = flip b₁\n")));
      Hashtbl.replace disk lib_path lib_text;
      step "read the import from disk"
        (notification "textDocument/didChange"
           (changed root_uri 8 (root "other : C\nother = c\n")));
      require ((statistics ()).hits >= 6) "too few rechecks restored imports")
