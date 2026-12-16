let describe, require, fail = Test.(describe, require, fail)

let equal_int, equal_string, assert_eq =
  Test.(equal_int, equal_string, assert_eq)

let contains = Test.contains

let config fields =
  match Suggest.parse_config (Some (Json.parse fields)) with
  | Ok (Some config) -> config
  | Ok None -> fail "the suggester stayed disabled"
  | Error message -> fail message

let subject =
  {
    Suggest.goal_type = Some "A";
    context = [ { name = "x"; type_ = "A" } ];
    source = Some "id x = ?";
    diagnostic = None;
    rejected = [ ("y", "Not in scope: y") ];
  }

let () =
  describe "suggest" @@ fun it ->
  it "should stay off unless a command is configured" (fun () ->
      assert_eq ~expected:(Ok None) (Suggest.parse_config None);
      assert_eq ~expected:(Ok None) (Suggest.parse_config (Some Json.null));
      assert_eq ~expected:(Ok None)
        (Suggest.parse_config (Some (Json.parse "{\"model\":\"m\"}")));
      require
        (Result.is_error
           (Suggest.parse_config (Some (Json.parse "{\"command\":\"claude\"}"))))
        "a command string was accepted";
      require
        (Result.is_error
           (Suggest.parse_config
              (Some (Json.parse "{\"command\":[\"p\"],\"timeoutSeconds\":600}"))))
        "an unbounded timeout was accepted");
  it "should read the provider command and defaults" (fun () ->
      let config = config "{\"command\":[\"provider\",\"--fast\"]}" in
      equal_string ~expected:"provider" config.program;
      assert_eq ~expected:[ "--fast" ] config.arguments;
      require config.send_context "context is sent by default";
      require (not config.send_source) "source is not sent by default";
      equal_int ~expected:5 config.max_suggestions;
      let invocation = Suggest.invocation config "{}" in
      equal_string ~expected:"{}" invocation.input;
      equal_int ~expected:Suggest.max_reply_bytes invocation.output_limit);
  it "should send only what the configuration enables" (fun () ->
      let quiet =
        config "{\"command\":[\"p\"],\"sendContext\":false,\"model\":\"m\"}"
      in
      let request = Suggest.request quiet Suggest.Fill subject in
      require (contains request "\"task\":\"fill\"") request;
      require (contains request "\"goal\":\"A\"") request;
      require (contains request "\"model\":\"m\"") request;
      require (contains request "\"rejected\"") request;
      require (not (contains request "\"context\"")) "context was sent";
      require (not (contains request "id x = ?")) "source was sent";
      let open_ = config "{\"command\":[\"p\"],\"sendSource\":true}" in
      let request = Suggest.request open_ Suggest.Explain subject in
      require (contains request "\"task\":\"explain\"") request;
      require (contains request "\"context\"") request;
      require (contains request "id x = ?") request);
  it "should bound every request" (fun () ->
      let huge = String.make (1024 * 1024) 'x' in
      let request =
        Suggest.request
          (config "{\"command\":[\"p\"],\"sendSource\":true}")
          Suggest.Fill
          {
            subject with
            source = Some huge;
            context =
              List.init 300 (fun _ -> { Suggest.name = huge; type_ = huge });
          }
      in
      require
        (String.length request <= Suggest.max_request_bytes)
        "the request exceeded its budget");
  it "should parse suggestions and an explanation" (fun () ->
      let config = config "{\"command\":[\"p\"],\"maxSuggestions\":2}" in
      match
        Suggest.parse_reply config
          "{\"suggestions\":[\"x\",\"\",\"two\\nlines\",\"y\",\"z\"],\"explanation\":\" \
           a goal \"}"
      with
      | Ok reply ->
          assert_eq ~expected:[ "x"; "y" ] reply.suggestions;
          assert_eq ~expected:(Some "a goal") reply.explanation
      | Error message -> fail message);
  it "should report malformed and failed replies" (fun () ->
      let config = config "{\"command\":[\"p\"]}" in
      require
        (Result.is_error (Suggest.parse_reply config "not json"))
        "text was read as a reply";
      require
        (Result.is_error (Suggest.parse_reply config "[]"))
        "an array was read as a reply";
      match Suggest.parse_reply config "{\"error\":\"quota\"}" with
      | Error message -> require (contains message "quota") message
      | Ok _ -> fail "a provider error was read as a reply")
