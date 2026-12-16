module Routes = Infoview_bridge.Routes

let describe, assert_eq, require = Test.(describe, assert_eq, require)
let contains = Test.contains

let () =
  describe "routes" @@ fun it ->
  let config : Routes.config = { port = 4242; token = "secret" } in
  let request ?(host = "127.0.0.1:4242") ?(headers = "") method_ target =
    let head =
      Printf.sprintf "%s %s HTTP/1.1\r\nHost: %s\r\n%s\r\n" method_ target host
        headers
    in
    match Http.parse_head head with
    | Ok request -> Routes.route config request
    | Error _ -> Test.fail head
  in
  let status = function
    | Routes.Respond response -> int_of_string (String.sub response 9 3)
    | Routes.Events -> -1
    | Routes.Message _ -> -2
  in
  let read path = In_channel.with_open_bin path In_channel.input_all in

  it "should serve the embedded page with a strict policy" (fun () ->
      List.iter
        (fun (target, file, kind) ->
          match request "GET" target with
          | Routes.Respond response ->
              require
                (String.starts_with ~prefix:"HTTP/1.1 200 OK" response)
                target;
              require (contains response ("Content-Type: " ^ kind)) kind;
              require
                (contains response "Content-Security-Policy: default-src 'none'")
                "csp";
              require
                (contains response "X-Content-Type-Options: nosniff")
                "nosniff";
              require
                (String.ends_with ~suffix:("\r\n\r\n" ^ read file) response)
                file
          | _ -> Test.fail target)
        [
          ("/", "../dist/index.html", "text/html");
          ("/index.html", "../dist/index.html", "text/html");
          ("/infoview.js", "../dist/infoview.js", "text/javascript");
          ("/infoview.css", "../dist/infoview.css", "text/css");
        ]);

  it "should refuse other hosts, origins and sites" (fun () ->
      assert_eq ~expected:403
        (status (request ~host:"evil.example:4242" "GET" "/"));
      assert_eq ~expected:403
        (status (request ~host:"127.0.0.1:4243" "GET" "/"));
      assert_eq ~expected:200
        (status (request ~host:"LOCALHOST:4242" "GET" "/"));
      assert_eq ~expected:403
        (status
           (request ~headers:"Origin: http://evil.example\r\n" "GET"
              "/events?token=secret"));
      assert_eq ~expected:403
        (status (request ~headers:"Sec-Fetch-Site: cross-site\r\n" "GET" "/"));
      assert_eq ~expected:(-1)
        (status
           (request
              ~headers:
                "Origin: http://127.0.0.1:4242\r\n\
                 Sec-Fetch-Site: same-origin\r\n"
              "GET" "/events?token=secret"));
      match Http.parse_head "GET / HTTP/1.1\r\n\r\n" with
      | Ok bare -> assert_eq ~expected:403 (status (Routes.route config bare))
      | Error _ -> Test.fail "bare");

  it "should open the event stream only with the token" (fun () ->
      assert_eq ~expected:(-1) (status (request "GET" "/events?token=secret"));
      assert_eq ~expected:401 (status (request "GET" "/events?token=secrex"));
      assert_eq ~expected:401 (status (request "GET" "/events"));
      require (contains Routes.stream_head "text/event-stream") "stream type");

  it "should accept bounded JSON messages with the bearer token" (fun () ->
      let post ?(token = "secret") ?(kind = "application/json") ?(client = "3")
          length =
        request
          ~headers:
            (Printf.sprintf
               "Authorization: Bearer %s\r\n\
                Content-Type: %s\r\n\
                X-Ag2o-Client: %s\r\n\
                Content-Length: %d\r\n"
               token kind client length)
          "POST" "/rpc"
      in
      (match post 10 with
      | Routes.Message { client; length } ->
          assert_eq ~expected:3 client;
          assert_eq ~expected:10 length
      | _ -> Test.fail "message");
      require
        (post ~kind:"application/json; charset=utf-8" 1 <> Routes.Respond "")
        "charset";
      assert_eq ~expected:401 (status (post ~token:"wrong" 10));
      assert_eq ~expected:415 (status (post ~kind:"text/plain" 10));
      assert_eq ~expected:400 (status (post ~client:"x" 10));
      assert_eq ~expected:400 (status (post 0));
      assert_eq ~expected:413 (status (post (Routes.max_body + 1)));
      assert_eq ~expected:401 (status (request "POST" "/rpc")));

  it "should answer unknown paths and methods" (fun () ->
      assert_eq ~expected:404 (status (request "GET" "/secret"));
      assert_eq ~expected:405 (status (request "POST" "/"));
      assert_eq ~expected:405 (status (request "GET" "/rpc"));
      assert_eq ~expected:204 (int_of_string (String.sub Routes.accepted 9 3));
      assert_eq ~expected:"http://127.0.0.1:4242/#token=secret"
        (Routes.url config))
