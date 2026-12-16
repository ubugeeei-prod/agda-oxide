module Fixture = Lsp_fixture_test

let describe, require, fail = Test.(describe, require, fail)
let equal_int, equal_string, contains = Test.(equal_int, equal_string, contains)
let object_, field = Fixture.(object_, field)

let position line character =
  object_ [ ("line", Json.int line); ("character", Json.int character) ]

let at line character =
  object_
    [
      ("textDocument", Fixture.identifier); ("position", position line character);
    ]

let text value name = Json.render (field value name)

(* A session whose client configured [suggest], with [Fixture.goal] open. *)
let session ?provider suggest =
  let session = Lsp.create () in
  let options =
    match suggest with
    | None -> []
    | Some value ->
        [
          ( "initializationOptions",
            object_ [ ("ag2o", object_ [ ("suggest", Json.parse value) ]) ] );
        ]
  in
  ignore
    (Lsp.handle ?provider session
       (object_
          [
            ("jsonrpc", Json.string "2.0");
            ("id", Json.int 1);
            ("method", Json.string "initialize");
            ("params", object_ (("capabilities", object_ []) :: options));
          ]));
  ignore (Fixture.open_document session Fixture.goal);
  session

let request ?provider session method_ params =
  Lsp.handle ?provider session
    (object_
       [
         ("jsonrpc", Json.string "2.0");
         ("id", Json.int 7);
         ("method", Json.string method_);
         ("params", params);
       ])

let error step =
  match Json.member (Fixture.only step) "error" with
  | Some error -> (Fixture.int_field error "code", text error "message")
  | None -> fail "expected an error"

let configured = "{\"command\":[\"fake-provider\",\"--json\"]}"

let () =
  describe "lsp assist" @@ fun it ->
  it "should stay off without a configured provider command" (fun () ->
      let provider _ = fail "an unconfigured provider ran" in
      let session = session ~provider None in
      let code, message =
        error (request ~provider session "ag2o/suggest" (at 1 9))
      in
      equal_int ~expected:(-32803) code;
      require (contains message "off") message);
  it "should offer only suggestions the checker accepts" (fun () ->
      let seen = ref [] in
      let provider (invocation : Suggest.invocation) =
        seen := invocation :: !seen;
        Ok
          "{\"suggestions\":[\"Set\",\"x\",\"y\"],\"explanation\":\"x has type \
           A\"}"
      in
      let session = session ~provider (Some configured) in
      let reply =
        Fixture.result (request ~provider session "ag2o/suggest" (at 1 9))
      in
      (match field reply "fills" with
      | Json.Array [ fill ] -> equal_string ~expected:"\"x\"" (text fill "text")
      | other -> fail ("expected one checked fill: " ^ Json.render other));
      (match field reply "rejected" with
      | Json.Array [ first; second ] ->
          equal_string ~expected:"\"Set\"" (text first "text");
          equal_string ~expected:"\"y\"" (text second "text")
      | other -> fail ("expected two refused suggestions: " ^ Json.render other));
      equal_string ~expected:"false"
        (text (field reply "explanation") "verified");
      match !seen with
      | [ invocation ] ->
          equal_string ~expected:"fake-provider" invocation.program;
          Test.assert_eq ~expected:[ "--json" ] invocation.arguments;
          require (contains invocation.input "\"goal\":\"A\"") invocation.input;
          require (contains invocation.input "\"context\"") invocation.input;
          require
            (not (contains invocation.input "id A x"))
            "source was sent without sendSource"
      | _ -> fail "expected one provider call");
  it "should report a failed provider without a fill" (fun () ->
      let provider _ = Error "timed out" in
      let session = session ~provider (Some configured) in
      let code, message =
        error (request ~provider session "ag2o/suggest" (at 1 9))
      in
      equal_int ~expected:(-32803) code;
      require (contains message "timed out") message;
      let provider _ = Ok "not json" in
      let code, _ = error (request ~provider session "ag2o/suggest" (at 1 9)) in
      equal_int ~expected:(-32803) code);
  it "should refuse a host without a provider and a malformed setting"
    (fun () ->
      let hostless = session (Some configured) in
      let code, message = error (request hostless "ag2o/suggest" (at 1 9)) in
      equal_int ~expected:(-32803) code;
      require (contains message "cannot run") message;
      let malformed = session (Some "{\"command\":\"claude\"}") in
      let _, message = error (request malformed "ag2o/suggest" (at 1 9)) in
      require (contains message "ag2o.suggest") message);
  it "should label an explanation as unverified" (fun () ->
      let provider (invocation : Suggest.invocation) =
        require
          (contains invocation.input "\"task\":\"explain\"")
          invocation.input;
        Ok "{\"explanation\":\"The goal asks for an A.\"}"
      in
      let session = session ~provider (Some configured) in
      let reply =
        Fixture.result (request ~provider session "ag2o/explain" (at 1 9))
      in
      let explanation = field reply "explanation" in
      equal_string ~expected:"\"The goal asks for an A.\""
        (text explanation "text");
      equal_string ~expected:"false" (text explanation "verified");
      let code, _ = error (request ~provider session "ag2o/suggest" (at 0 0)) in
      equal_int ~expected:(-32602) code)
