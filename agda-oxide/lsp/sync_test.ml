let describe, require, equal_int, raises =
  Test.(describe, require, equal_int, raises)

let fail, assert_eq, equal_string = Test.(fail, assert_eq, equal_string)

let () =
  describe "sync" @@ fun it ->
  let object_ = Json.object_ in
  let did_open workspace value =
    Sync.did_open (Sync.create workspace) None
      (Sync.parse_open (Wire.require_object value))
    |> List.hd
  in
  let did_change workspace value =
    Sync.did_change (Sync.create workspace) None (Wire.require_object value)
    |> List.hd
  in
  let did_close workspace value =
    let _, document = Wire.document workspace (Wire.require_object value) in
    Sync.did_close (Sync.create workspace) None document |> List.hd
  in
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let uri = "file:///a.agda" in
  let valid = "id : (A : Set) → A → A\nid A x = x\n" in
  let broken = "id : (A : Set) → A → A\nid A x = A\n" in
  let item ?(language = "agda") version text =
    object_
      [
        ( "textDocument",
          object_
            [
              ("uri", Json.string uri);
              ("languageId", Json.string language);
              ("version", Json.int version);
              ("text", Json.string text);
            ] );
      ]
  in
  let change version changes =
    object_
      [
        ( "textDocument",
          object_ [ ("uri", Json.string uri); ("version", Json.int version) ] );
        ("contentChanges", Json.array changes);
      ]
  in
  let full text = object_ [ ("text", Json.string text) ] in
  let published message = field message "params" in
  let count message =
    match field (published message) "diagnostics" with
    | Json.Array list -> List.length list
    | _ -> fail "diagnostics are not an array"
  in
  let rejected run =
    raises ~expected:"an invalid request"
      ~matches:(function
        | Wire.Request_error (-32602, _)
        | Sync.Rejected_update { error = Wire.Request_error (-32602, _); _ } ->
            true
        | _ -> false)
      (fun () -> ignore (run ()))
  in
  it "should publish diagnostics for the opened version" (fun () ->
      let workspace = Workspace.create () in
      let message = did_open workspace (item 3 valid) in
      equal_int ~expected:3 (int_field (published message) "version");
      equal_int ~expected:0 (count message);
      assert_eq ~show:Json.render ~expected:(Json.string uri)
        (field (published message) "uri"));
  it "should report a type error as one error diagnostic" (fun () ->
      let workspace = Workspace.create () in
      let message = did_open workspace (item 1 broken) in
      equal_int ~expected:1 (count message);
      match field (published message) "diagnostics" with
      | Json.Array [ diagnostic ] ->
          equal_int ~expected:1 (int_field diagnostic "severity");
          equal_int ~expected:1
            (int_field (field (field diagnostic "range") "start") "line")
      | _ -> fail "expected one diagnostic");
  it "should open only Agda documents" (fun () ->
      let workspace = Workspace.create () in
      rejected (fun () -> did_open workspace (item ~language:"haskell" 1 valid));
      assert_eq ~expected:None (Workspace.find workspace ~uri));
  it "should replace the whole text on a change" (fun () ->
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 1 valid));
      let message = did_change workspace (change 2 [ full broken ]) in
      equal_int ~expected:2 (int_field (published message) "version");
      equal_int ~expected:1 (count message);
      (* Of several changes in one message only the last text counts. *)
      let message =
        did_change workspace (change 3 [ full broken; full valid ])
      in
      equal_int ~expected:0 (count message);
      (* No change at all keeps the text and takes the new version. *)
      let message = did_change workspace (change 4 []) in
      equal_int ~expected:4 (int_field (published message) "version");
      equal_int ~expected:0 (count message));
  it "should leave the snapshot alone for a stale version" (fun () ->
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 5 valid));
      let stale version =
        raises ~expected:"a stale version"
          ~matches:(function Workspace.Stale_version -> true | _ -> false)
          (fun () ->
            ignore (did_change workspace (change version [ Json.null ])))
      in
      stale 5;
      stale 4;
      match Workspace.find workspace ~uri with
      | Some document ->
          equal_int ~expected:5 (Workspace.version document);
          require
            (Result.is_ok (Workspace.check document))
            "the text was replaced"
      | None -> fail "a stale change closed the document");
  it "should close the document after an unusable change" (fun () ->
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 1 valid));
      let ranged =
        object_ [ ("range", object_ []); ("text", Json.string "x") ]
      in
      (match did_change workspace (change 2 [ ranged ]) with
      | _ -> fail "applied a malformed range"
      | exception
          Sync.Rejected_update
            {
              uri = closed;
              error = Wire.Request_error (-32602, message);
              diagnostics;
            } ->
          equal_string ~expected:uri closed;
          require
            (Test.contains message "reopen the document")
            "expected a request to reopen";
          assert_eq ~expected:[ Wire.publish ~uri [] ] diagnostics);
      (* The client and the server no longer agree on the text. *)
      assert_eq ~expected:None (Workspace.find workspace ~uri));
  it "should bound the changes and edit work of one message" (fun () ->
      (* Conformance with `replay-count`, `range-charge`, and `within-budget`
         in sync.agda: one message replays at most 4096 changes, and each
         ranged edit is charged the bytes it reads and writes out of 64 MiB.
         After a 1 MiB whole text, the k-th one-byte insertion costs
         2 MiB + 2k + 1 bytes, so 31 insertions fit and 32 do not. *)
      let exhausted run =
        raises ~expected:"a resource error"
          ~matches:(function
            | Sync.Rejected_update { error = Wire.Request_error (-32001, _); _ }
              ->
                true
            | _ -> false)
          (fun () -> ignore (run ()))
      in
      let accepted changes =
        let workspace = Workspace.create () in
        ignore (did_open workspace (item 1 valid));
        equal_int ~expected:2
          (int_field
             (published (did_change workspace (change 2 changes)))
             "version")
      in
      let refused changes =
        let workspace = Workspace.create () in
        ignore (did_open workspace (item 1 valid));
        exhausted (fun () -> did_change workspace (change 2 changes))
      in
      accepted (List.init 4096 (fun _ -> full valid));
      refused (List.init 4097 (fun _ -> full valid));
      let base =
        valid ^ String.make ((1024 * 1024) - String.length valid) '\n'
      in
      let origin =
        object_ [ ("line", Json.int 0); ("character", Json.int 0) ]
      in
      let insert =
        object_
          [
            ("range", object_ [ ("start", origin); ("end", origin) ]);
            ("text", Json.string "\n");
          ]
      in
      let insertions count = full base :: List.init count (fun _ -> insert) in
      accepted (insertions 31);
      refused (insertions 32));
  it "should clear the diagnostics on close" (fun () ->
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 1 broken));
      let identifier =
        object_ [ ("textDocument", object_ [ ("uri", Json.string uri) ]) ]
      in
      let message = did_close workspace identifier in
      equal_int ~expected:0 (count message);
      assert_eq ~expected:None (Json.member (published message) "version");
      assert_eq ~expected:None (Workspace.find workspace ~uri);
      rejected (fun () -> did_close workspace identifier));
  let open_file sync files uri text =
    Sync.did_open sync files
      (Sync.parse_open
         (Wire.require_object
            (object_
               [
                 ( "textDocument",
                   object_
                     [
                       ("uri", Json.string uri);
                       ("languageId", Json.string "agda");
                       ("version", Json.int 1);
                       ("text", Json.string text);
                     ] );
               ])))
  in
  let change_file sync files uri version changes =
    Sync.did_change sync files
      (Wire.require_object
         (object_
            [
              ( "textDocument",
                object_
                  [ ("uri", Json.string uri); ("version", Json.int version) ] );
              ("contentChanges", Json.array changes);
            ]))
  in
  let disk =
    Some
      {
        Sync.includes = [];
        read = (fun _ ~limit:_ -> Ok None);
        libraries = None;
      }
  in
  let base = "file:///p/Base.agda" in
  let main = "file:///p/Main.agda" in
  let base_text = "module Base where\nU : Set₁\nU = Set\n" in
  let main_text = "module Main where\nopen import Base\nV : Set₁\nV = U\n" in
  let transcript steps =
    String.concat ""
      (List.map
         (fun (label, messages) ->
           Printf.sprintf "> %s\n%s" label
             (String.concat ""
                (List.map (fun message -> Json.render message ^ "\n") messages)))
         steps)
  in
  it "should snapshot open imports refreshing their dependents" (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      let opened_base = open_file sync disk base base_text in
      let opened_main = open_file sync disk main main_text in
      let broken =
        change_file sync disk base 2
          [ full "module Base where\nU : Set₁\nU = Set₁\n" ]
      in
      let same = change_file sync disk base 3 [] in
      let renamed =
        change_file sync disk base 4
          [ full "module Base where\nW : Set₁\nW = Set\n" ]
      in
      let _, document =
        Wire.document (Sync.workspace sync)
          (Wire.require_object
             (object_
                [ ("textDocument", object_ [ ("uri", Json.string base) ]) ]))
      in
      let closed = Sync.did_close sync disk document in
      Snap.check ~file:".snap/imports.snap"
        ~path:"agda-oxide/lsp/.snap/imports.snap"
        (transcript
           [
             ("open Base", opened_base);
             ("open Main", opened_main);
             ("break Base", broken);
             ("unchanged Base", same);
             ("rename in Base", renamed);
             ("close Base", closed);
           ]));
  it "should refuse a second open of the same file path" (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      ignore (open_file sync disk base base_text);
      raises ~expected:"an already open path"
        ~matches:(function Workspace.Already_open -> true | _ -> false)
        (fun () ->
          ignore (open_file sync disk "file:///p/./Base.agda" base_text)));
  it "should validate watched file events before refreshing" (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      let watch files changes =
        Sync.did_change_watched_files sync files
          (Wire.require_object (object_ [ ("changes", changes) ]))
      in
      let event ?(kind = 2) uri =
        object_ [ ("uri", Json.string uri); ("type", Json.int kind) ]
      in
      assert_eq ~expected:[] (watch None Json.null);
      rejected (fun () -> watch disk Json.null);
      rejected (fun () -> watch disk (Json.array [ event ~kind:0 base ]));
      rejected (fun () -> watch disk (Json.array [ event ~kind:4 base ]));
      require
        (watch disk
           (Json.array
              [ event ~kind:1 base; event ~kind:3 "file:///p/Notes.txt" ])
        = [])
        "an unrelated event refreshed a document";
      let resource run =
        raises ~expected:"a resource error"
          ~matches:(function
            | Wire.Request_error (-32001, _) -> true | _ -> false)
          (fun () -> ignore (run ()))
      in
      resource (fun () ->
          watch disk (Json.array (List.init 4097 (fun _ -> event base))));
      let long = "file:///" ^ String.make (64 * 1024) 'p' in
      resource (fun () -> watch disk (Json.array [ event long; event long ])));
  it "should reject malformed ranged changes and close the document" (fun () ->
      let position line character =
        object_ [ ("line", Json.int line); ("character", Json.int character) ]
      in
      let ranged first last =
        object_
          [
            ("range", object_ [ ("start", first); ("end", last) ]);
            ("text", Json.string "x");
          ]
      in
      List.iter
        (fun changes ->
          let workspace = Workspace.create () in
          ignore (did_open workspace (item 1 valid));
          rejected (fun () -> did_change workspace (change 2 changes));
          assert_eq ~expected:None (Workspace.find workspace ~uri))
        [
          [ object_ [ ("text", Json.string "x"); ("rangeLength", Json.int 1) ] ];
          [ ranged (position (-1) 0) (position 0 0) ];
          [ ranged (position 0 (-1)) (position 0 0) ];
          [ ranged (position 1 0) (position 0 0) ];
          [ ranged (position 0 2) (position 0 1) ];
        ];
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 1 valid));
      rejected (fun () ->
          Sync.did_change (Sync.create workspace) None
            (Wire.require_object
               (object_
                  [
                    ( "textDocument",
                      object_
                        [ ("uri", Json.string uri); ("version", Json.int 2) ] );
                    ("contentChanges", Json.null);
                  ]))));
  it "should search proofs through open imports" (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      ignore (open_file sync disk base base_text);
      ignore
        (open_file sync disk main
           "module Main where\nopen import Base\nf : U → U\nf x = ?\n");
      let document =
        Option.get (Workspace.find (Sync.workspace sync) ~uri:main)
      in
      (match Sync.prove sync disk document with
      | Ok result ->
          assert_eq ~expected:[ "x" ]
            (List.map
               (fun (solution : Prove.solution) -> solution.replacement)
               result.solutions)
      | Error error -> fail error.message);
      match Sync.prove sync None document with
      | Error error ->
          equal_string ~expected:"module not found: Base" error.message
      | Ok _ -> fail "a proof without the file view found the import");
  it "should republish dependents when a rejected change closes an import"
    (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      ignore (open_file sync disk base base_text);
      ignore (open_file sync disk main main_text);
      let reversed =
        object_
          [
            ( "range",
              object_
                [
                  ( "start",
                    object_ [ ("line", Json.int 1); ("character", Json.int 0) ]
                  );
                  ( "end",
                    object_ [ ("line", Json.int 0); ("character", Json.int 0) ]
                  );
                ] );
            ("text", Json.string "");
          ]
      in
      match change_file sync disk base 2 [ reversed ] with
      | _ -> fail "a reversed range was applied"
      | exception
          Sync.Rejected_update
            { uri; error = Wire.Request_error (-32602, _); diagnostics } ->
          equal_string ~expected:base uri;
          (match diagnostics with
          | [ cleared; refreshed ] ->
              assert_eq ~expected:(Wire.publish ~uri:base []) cleared;
              assert_eq ~expected:(Json.string main)
                (field (published refreshed) "uri")
          | _ -> fail "expected to clear the import and refresh its dependent");
          assert_eq ~expected:None
            (Workspace.find (Sync.workspace sync) ~uri:base));
  it "should index long lines and reject positions inside a surrogate pair"
    (fun () ->
      let long = "-- " ^ String.make 5000 'x' ^ "\n" in
      let position line character =
        object_ [ ("line", Json.int line); ("character", Json.int character) ]
      in
      let ranged (first_line, first) (last_line, last) text =
        object_
          [
            ( "range",
              object_
                [
                  ("start", position first_line first);
                  ("end", position last_line last);
                ] );
            ("text", Json.string text);
          ]
      in
      let workspace = Workspace.create () in
      ignore (did_open workspace (item 1 (long ^ valid)));
      let message =
        did_change workspace
          (change 2 [ ranged (2, 9) (2, 10) "A"; ranged (2, 9) (2, 10) "x" ])
      in
      equal_int ~expected:0 (count message);
      let message =
        did_change workspace
          (change 3 [ full (long ^ broken); ranged (2, 9) (2, 10) "x" ])
      in
      equal_int ~expected:0 (count message);
      let source =
        Source.bytes
          (Workspace.source (Option.get (Workspace.find workspace ~uri)))
      in
      equal_string ~expected:(long ^ valid) source;
      rejected (fun () ->
          did_change workspace
            (change 4 [ full (long ^ "-- 😀\n"); ranged (1, 4) (1, 4) "x" ])));
  it "should publish a lexical error of a file-backed document" (fun () ->
      let sync = Sync.create (Workspace.create ()) in
      match open_file sync disk base "module Base where\nx = \"open\n" with
      | [ message ] -> (
          equal_int ~expected:1 (count message);
          match field (published message) "diagnostics" with
          | Json.Array [ diagnostic ] ->
              equal_int ~expected:1
                (int_field (field (field diagnostic "range") "start") "line")
          | _ -> fail "expected one diagnostic")
      | _ -> fail "expected one publication")
