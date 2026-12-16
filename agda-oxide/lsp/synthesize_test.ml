module Fixture = Lsp_fixture_test

let describe, assert_eq, equal_int, equal_string, fail =
  Test.(describe, assert_eq, equal_int, equal_string, fail)

let object_, field, result, call = Fixture.(object_, field, result, call)
let error_code, uri = Fixture.(error_code, uri)

let position line character =
  object_ [ ("line", Json.int line); ("character", Json.int character) ]

let at line character =
  object_
    [
      ("textDocument", Fixture.identifier); ("position", position line character);
    ]

let text value name = Json.render (field value name)
let nat = "data Nat : Set where\n  zero : Nat\n  suc : Nat → Nat\n"

let command ?(version = 1) session name goal =
  call ~id:9 session "workspace/executeCommand"
    (object_
       [
         ("command", Json.string name);
         ( "arguments",
           Json.array
             [
               object_
                 [
                   ("uri", Json.string uri);
                   ("version", Json.int version);
                   ("goal", Json.string goal);
                 ];
             ] );
       ])

let proposed step =
  let edit = field (result step) "edit" in
  match field edit "documentChanges" with
  | Json.Array [ change ] -> (
      match field change "edits" with
      | Json.Array [ edit ] -> Json.render (field edit "newText")
      | _ -> fail "expected one edit")
  | _ -> fail "expected one document change"

let opened text =
  let session = Lsp.create () in
  ignore (Fixture.initialize session);
  ignore (Fixture.open_document session text);
  session

let () =
  describe "lsp synthesis" @@ fun it ->
  it "should advertise synthesis, its commands, and completion" (fun () ->
      let session = Lsp.create () in
      let capabilities =
        field (result (Fixture.initialize session)) "capabilities"
      in
      let ag2o = field (field capabilities "experimental") "ag2o" in
      assert_eq ~expected:(Some (Json.bool true)) (Json.member ag2o "synthesis");
      let commands = Json.render (field ag2o "commands") in
      Test.require (Test.contains commands "\"ag2o.auto\"") "auto advertised";
      Test.require
        (Test.contains commands "\"ag2o.solveOne\"")
        "solveOne advertised";
      Test.require
        (Option.is_some (Json.member capabilities "completionProvider"))
        "completion advertised");
  it "should list checked fills cheapest first with their edits" (fun () ->
      let session = opened (nat ^ "f : Nat → Nat\nf n = ?\n") in
      let reply = result (call session "ag2o/fills" (at 4 6)) in
      equal_string ~expected:"1" (text reply "version");
      equal_string
        ~expected:
          "{\"start\":{\"line\":4,\"character\":6},\"end\":{\"line\":4,\"character\":7}}"
        (text reply "range");
      match field reply "fills" with
      | Json.Array (first :: rest) ->
          equal_string ~expected:"\"n\"" (text first "text");
          Test.require
            (List.exists (fun fill -> text fill "text" = "\"suc n\"") rest)
            "suc n is offered";
          Test.require
            (Test.contains (text first "edit") "\"newText\":\"n\"")
            "the edit inserts the fill"
      | other -> fail ("expected fills: " ^ Json.render other));
  it "should answer outside a goal without fills" (fun () ->
      let session = opened (nat ^ "f : Nat → Nat\nf n = ?\n") in
      let reply = result (call session "ag2o/fills" (at 0 2)) in
      assert_eq ~expected:None (Json.member reply "range");
      equal_string ~expected:"[]" (text reply "fills"));
  it "should fill a goal with auto" (fun () ->
      let session = opened (nat ^ "f : Nat → Nat\nf n = ?\n") in
      equal_string ~expected:"\"n\""
        (proposed (command session "ag2o.auto" "0"));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.auto" "0" ~version:2));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.auto" "5")));
  it "should solve only a goal with one checked fill" (fun () ->
      let session = opened "id : (A : Set) → A → A\nid A x = ?\n" in
      equal_string ~expected:"\"x\""
        (proposed (command session "ag2o.solveOne" "0"));
      let ambiguous = opened (nat ^ "f : Nat → Nat\nf n = ?\n") in
      equal_int ~expected:(-32803)
        (error_code (command ambiguous "ag2o.solveOne" "0")));
  it "should refuse auto without a checked fill" (fun () ->
      let session = opened "bad : (A : Set) → A\nbad A = ?\n" in
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.auto" "0")));
  it "should offer fills as completion items replacing the goal" (fun () ->
      let session = opened (nat ^ "f : Nat → Nat\nf n = ?\n") in
      let reply = result (call session "textDocument/completion" (at 4 7)) in
      (match field reply "items" with
      | Json.Array (first :: _) ->
          equal_string ~expected:"\"n\"" (text first "label");
          equal_string ~expected:"\"?\"" (text first "filterText");
          equal_string ~expected:"\"n\""
            (text (field first "textEdit") "newText")
      | other -> fail ("expected items: " ^ Json.render other));
      equal_string ~expected:"null"
        (Json.render (result (call session "textDocument/completion" (at 0 0)))))

let () =
  describe "lsp fill actions" @@ fun it ->
  let actions session ?trigger line character =
    let context =
      object_
        ([ ("diagnostics", Json.array []) ]
        @
        match trigger with
        | Some kind -> [ ("triggerKind", Json.int kind) ]
        | None -> [])
    in
    result
      (call session "textDocument/codeAction"
         (object_
            [
              ("textDocument", Fixture.identifier);
              ("range", Fixture.range (line, character) (line, character));
              ("context", context);
            ]))
  in
  let proof_client () =
    let session = Lsp.create () in
    ignore
      (call session "initialize"
         (object_
            [
              ( "capabilities",
                object_
                  [
                    ( "workspace",
                      object_
                        [
                          ( "workspaceEdit",
                            object_ [ ("documentChanges", Json.bool true) ] );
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
                                              Json.array
                                                [ Json.string "quickfix" ] );
                                          ] );
                                    ] );
                              ] );
                        ] );
                  ] );
            ]));
    ignore (Fixture.open_document session (nat ^ "f : Nat → Nat\nf n = ?\n"));
    session
  in
  let titles value =
    match value with
    | Json.Array actions -> List.map (fun action -> text action "title") actions
    | _ -> fail "expected an action array"
  in
  it "should offer the cached fills only once a search ran" (fun () ->
      let session = proof_client () in
      equal_int ~expected:0
        (List.length
           (List.filter
              (fun title -> Test.contains title "Fill goal with")
              (titles (actions session ~trigger:2 4 6))));
      let invoked = titles (actions session ~trigger:1 4 6) in
      Test.require
        (List.mem "\"Fill goal with n\"" invoked)
        ("expected a fill action: " ^ String.concat ", " invoked);
      Test.require
        (List.mem "\"Fill goal with n\""
           (titles (actions session ~trigger:2 4 6)))
        "an automatic request reads the cache")
