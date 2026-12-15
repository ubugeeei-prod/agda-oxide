let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail = Test.(raises, fail)
let assert_eq, equal_string = Test.(assert_eq, equal_string)
let failf = Test.failf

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
  let disk = Some { Sync.includes = []; read = (fun _ ~limit:_ -> Ok None) } in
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

(* A randomized differential test of incremental synchronization. The
   reference below decodes the text independently: lines end at LF, CRLF, or
   a lone CR, a character counts one UTF-16 unit below U+10000 and two above,
   a column past a line's end clamps to that end, and a column between the
   two units of a pair is refused. Ranged edits apply in order, each to the
   text the previous one produced. *)
let () =
  describe "sync differential" @@ fun it ->
  let object_ = Json.object_ in
  let uri = "file:///edited.agda" and fresh_uri = "file:///fresh.agda" in
  let opening uri version text =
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
  let changing version changes =
    object_
      [
        ( "textDocument",
          object_ [ ("uri", Json.string uri); ("version", Json.int version) ] );
        ("contentChanges", Json.array changes);
      ]
  in
  let ranged (first_line, first) (last_line, last) text =
    let position line character =
      object_ [ ("line", Json.int line); ("character", Json.int character) ]
    in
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
  (* The byte ranges of each line's content, without its terminator. *)
  let lines text =
    let length = String.length text in
    let rec go start index acc =
      if index >= length then List.rev ((start, length) :: acc)
      else
        match text.[index] with
        | '\n' -> go (index + 1) (index + 1) ((start, index) :: acc)
        | '\r' when index + 1 < length && text.[index + 1] = '\n' ->
            go (index + 2) (index + 2) ((start, index) :: acc)
        | '\r' -> go (index + 1) (index + 1) ((start, index) :: acc)
        | _ -> go start (index + 1) acc
    in
    Array.of_list (go 0 0 [])
  in
  let width code = if code >= 0x10000 then 2 else 1 in
  let units text (start, stop) =
    let rec go offset total =
      if offset >= stop then total
      else
        let decoded = String.get_utf_8_uchar text offset in
        go
          (offset + Uchar.utf_decode_length decoded)
          (total + width (Uchar.to_int (Uchar.utf_decode_uchar decoded)))
    in
    go start 0
  in
  (* The byte offset of a position, or [None] inside a surrogate pair. *)
  let offset text table (line, character) =
    let start, stop = table.(line) in
    let rec go offset seen =
      if seen = character || offset >= stop then Some offset
      else
        let decoded = String.get_utf_8_uchar text offset in
        let seen =
          seen + width (Uchar.to_int (Uchar.utf_decode_uchar decoded))
        in
        if seen > character then None
        else go (offset + Uchar.utf_decode_length decoded) seen
    in
    go start 0
  in
  let fragments =
    [|
      "a";
      "Z";
      " ";
      "x";
      "\n";
      "\r\n";
      "\r";
      "\xc3\xa9";
      "\xe2\x86\x92";
      "\xf0\x9f\x98\x80";
      "\xf0\x9d\x94\xb8";
      "{-";
      "-}";
      "--";
      "\"";
      "\t";
    |]
  in
  let generate random size =
    String.concat ""
      (List.init size (fun _ ->
           fragments.(Random.State.int random (Array.length fragments))))
  in
  (* A position on an existing line, sometimes past its end. *)
  let position random text table =
    let line = Random.State.int random (Array.length table) in
    let length = units text table.(line) in
    (line, Random.State.int random (length + 3))
  in
  let diagnostics message =
    Option.get
      (Json.member (Option.get (Json.member message "params")) "diagnostics")
  in
  let session workspace =
    let sync = Sync.create workspace in
    ( (fun value ->
        Sync.did_open sync None (Sync.parse_open (Wire.require_object value))),
      fun value -> Sync.did_change sync None (Wire.require_object value) )
  in
  let run ~seed ~cases ~prefix =
    let random = Random.State.make [| 0x5eed; seed |] in
    for case = 1 to cases do
      let workspace = Workspace.create () in
      let did_open, did_change = session workspace in
      let initial = prefix ^ generate random (Random.State.int random 24) in
      ignore (did_open (opening uri 1 initial));
      let text = ref initial and version = ref 1 in
      for _message = 1 to 1 + Random.State.int random 4 do
        incr version;
        (* Replay a batch against the reference, refusing a split pair. *)
        let rec batch remaining current changes =
          if remaining = 0 then (current, List.rev changes, true)
          else if Random.State.int random 12 = 0 then
            let replacement = prefix ^ generate random 8 in
            batch (remaining - 1) replacement
              (object_ [ ("text", Json.string replacement) ] :: changes)
          else
            let table = lines current in
            let a = position random current table
            and b = position random current table in
            let first, last = if compare a b <= 0 then (a, b) else (b, a) in
            let inserted = generate random (Random.State.int random 4) in
            let change = ranged first last inserted :: changes in
            match (offset current table first, offset current table last) with
            | Some start, Some stop ->
                let next =
                  String.sub current 0 start ^ inserted
                  ^ String.sub current stop (String.length current - stop)
                in
                batch (remaining - 1) next change
            | _ -> (current, List.rev change, false)
        in
        let expected, changes, accepted =
          batch (1 + Random.State.int random 5) !text []
        in
        let label =
          Printf.sprintf "case %d.%d from %S with %s" case !version !text
            (Json.render (Json.array changes))
        in
        match did_change (changing !version changes) with
        | messages ->
            if not accepted then failf "%s: a split pair was accepted" label;
            let document = Option.get (Workspace.find workspace ~uri) in
            equal_string ~expected (Source.bytes (Workspace.source document));
            (* The edited document reports what a fresh one with its final
               text reports. *)
            let fresh = Workspace.create () in
            let fresh_open, _ = session fresh in
            let fresh_message =
              List.hd (fresh_open (opening fresh_uri !version expected))
            in
            assert_eq ~show:Json.render
              ~expected:(diagnostics fresh_message)
              (diagnostics (List.hd messages));
            text := expected
        | exception
            Sync.Rejected_update { error = Wire.Request_error (-32602, _); _ }
          when not accepted ->
            require
              (Workspace.find workspace ~uri = None)
              "a refused batch kept the document";
            incr version;
            ignore (did_open (opening uri !version !text))
        | exception error -> failf "%s: %s" label (Printexc.to_string error)
      done
    done
  in
  it "should apply random UTF-16 range edits like the reference text" (fun () ->
      run ~seed:1 ~cases:400 ~prefix:"");
  it "should apply random edits after a line longer than the prefix scan"
    (fun () ->
      (* Past 4096 bytes the edit resolves through the full position index
         instead of the bounded prefix scan. *)
      run ~seed:2 ~cases:120 ~prefix:("-- " ^ String.make 4200 'x' ^ "\n"))

(* A randomized differential test of re-checking open imports. Five open
   modules import each other through their in-memory texts. After every
   edit, each document's last published diagnostics must equal those of a
   fresh session opening the current texts without restoring checked
   imports, the republished documents must import the edited one directly
   or transitively (before or after the edit), and every other document
   whose fresh diagnostics changed must be among them. *)
let () =
  describe "sync re-check differential" @@ fun it ->
  let object_ = Json.object_ in
  let uri name = "file:///p/" ^ name ^ ".agda" in
  let names = [| "A"; "B"; "C"; "D"; "E" |] in
  (* Each module's variants and the modules each variant imports. *)
  let variants =
    [|
      [|
        ("module A where\nT : Set₁\nT = Set\n", []);
        ("module A where\nT : Set₁\nT = Set₁\n", []);
        ("module A where\nW : Set₁\nW = Set\n", []);
      |];
      [|
        ("module B where\nopen import A\nS : Set₁\nS = T\n", [ 0 ]);
        ("module B where\nopen import A\nS : Set₁\nS = Set₁\n", [ 0 ]);
        ("module B where\nS : Set₁\nS = Set\n", []);
      |];
      [|
        ("module C where\nopen import B\nR : Set₁\nR = S\n", [ 1 ]);
        ("module C where\nopen import B\nR : Set\nR = S\n", [ 1 ]);
        ("module C where\nR : Set₁\nR = Set\n", []);
      |];
      [|
        ("module D where\nX : Set₁\nX = Set\n", []);
        ("module D where\nX : Set\nX = Set\n", []);
        ("module D where\nY : Set₁\nY = Set\n", []);
      |];
      [|
        ( "module E where\n\
           open import A\n\
           open import D\n\
           Q : Set₁\n\
           Q = T\n\
           P : Set₁\n\
           P = X\n",
          [ 0; 3 ] );
        ("module E where\nopen import D\nP : Set₁\nP = X\n", [ 3 ]);
        ("module E where\nQ : Set₁\nQ = Set\n", []);
      |];
    |]
  in
  let disk = Some { Sync.includes = []; read = (fun _ ~limit:_ -> Ok None) } in
  let opening name version text =
    Sync.parse_open
      (Wire.require_object
         (object_
            [
              ( "textDocument",
                object_
                  [
                    ("uri", Json.string (uri name));
                    ("languageId", Json.string "agda");
                    ("version", Json.int version);
                    ("text", Json.string text);
                  ] );
            ]))
  in
  let changing name version text =
    Wire.require_object
      (object_
         [
           ( "textDocument",
             object_
               [
                 ("uri", Json.string (uri name)); ("version", Json.int version);
               ] );
           ( "contentChanges",
             Json.array [ object_ [ ("text", Json.string text) ] ] );
         ])
  in
  let field value name = Option.get (Json.member value name) in
  let record table messages =
    List.map
      (fun message ->
        let params = field message "params" in
        let target =
          match field params "uri" with Json.String uri -> uri | _ -> ""
        in
        Hashtbl.replace table target (field params "diagnostics");
        target)
      messages
  in
  (* The modules that import [target], directly or transitively. *)
  let importers chosen target =
    let rec reaches seen index =
      List.exists
        (fun next ->
          next = target
          || ((not (List.mem next seen)) && reaches (next :: seen) next))
        (snd variants.(index).(chosen.(index)))
    in
    List.filter (fun index -> reaches [ index ] index) [ 0; 1; 2; 3; 4 ]
  in
  (* The reference elaborates every import again; the session under test
     restores the checked imports it can. *)
  let fresh chosen =
    let import_limits = { Check.default_editor_limits with max_prefixes = 0 } in
    let sync = Sync.create (Workspace.create ~import_limits ()) in
    let table = Hashtbl.create 8 in
    List.iter
      (fun index ->
        ignore
          (record table
             (Sync.did_open sync disk
                (opening names.(index) 1
                   (fst variants.(index).(chosen.(index)))))))
      [ 0; 3; 1; 2; 4 ];
    table
  in
  it "should republish exactly the importers and agree with a fresh check"
    (fun () ->
      let random = Random.State.make [| 0x2e; 11 |] in
      let refreshed = ref 0 in
      for _case = 1 to 40 do
        let sync = Sync.create (Workspace.create ()) in
        let published = Hashtbl.create 8 in
        let chosen = Array.init 5 (fun _ -> Random.State.int random 3) in
        let versions = Array.make 5 1 in
        (* Open in a random order, so a module may be checked before the
           modules it imports are open. *)
        let order = Array.init 5 Fun.id in
        for index = 4 downto 1 do
          let other = Random.State.int random (index + 1) in
          let swap = order.(index) in
          order.(index) <- order.(other);
          order.(other) <- swap
        done;
        Array.iter
          (fun index ->
            ignore
              (record published
                 (Sync.did_open sync disk
                    (opening names.(index) 1
                       (fst variants.(index).(chosen.(index)))))))
          order;
        for _edit = 1 to 12 do
          let index = Random.State.int random 5 in
          let before = Array.copy chosen in
          let next = (chosen.(index) + 1 + Random.State.int random 2) mod 3 in
          chosen.(index) <- next;
          versions.(index) <- versions.(index) + 1;
          let expected = fresh chosen in
          let previous = Hashtbl.copy published in
          let targets =
            record published
              (Sync.did_change sync disk
                 (changing names.(index) versions.(index)
                    (fst variants.(index).(next))))
          in
          let label =
            Printf.sprintf "editing %s from %s to %s" names.(index)
              (String.concat ""
                 (Array.to_list (Array.map string_of_int before)))
              (String.concat ""
                 (Array.to_list (Array.map string_of_int chosen)))
          in
          let allowed =
            uri names.(index)
            :: List.map
                 (fun i -> uri names.(i))
                 (importers before index @ importers chosen index)
          in
          List.iter
            (fun target ->
              if not (List.mem target allowed) then
                Test.failf "%s republished the unrelated %s" label target)
            targets;
          refreshed := !refreshed + List.length targets - 1;
          Array.iteri
            (fun other name ->
              let key = uri name in
              let current = Hashtbl.find published key in
              let wanted = Hashtbl.find expected key in
              if current <> wanted then
                Test.failf "%s left %s with %s instead of %s" label name
                  (Json.render current) (Json.render wanted);
              if
                other <> index
                && Hashtbl.find previous key <> wanted
                && not (List.mem key targets)
              then Test.failf "%s did not republish %s" label name)
            names
        done
      done;
      require (!refreshed > 100) "too few dependents were republished")
