let describe, assert_eq, require = Test.(describe, assert_eq, require)
let invalid_argument = Test.invalid_argument

let () =
  describe "http" @@ fun it ->
  let parse text =
    match Http.head_end text with
    | None -> Test.fail "incomplete head"
    | Some length -> Http.parse_head (String.sub text 0 length)
  in
  let parsed text =
    match parse text with
    | Ok request -> request
    | Error (Http.Malformed message) -> Test.fail message
    | Error Http.Too_large -> Test.fail "too large"
  in
  let malformed text =
    match parse text with Error (Http.Malformed _) -> true | _ -> false
  in

  it "should find the end of a head with CRLF or LF line ends" (fun () ->
      assert_eq ~expected:(Some 18) (Http.head_end "GET / HTTP/1.1\r\n\r\nbody");
      assert_eq ~expected:(Some 16) (Http.head_end "GET / HTTP/1.1\n\nbody");
      assert_eq ~expected:None (Http.head_end "GET / HTTP/1.1\r\nHost: a\r\n");
      let long = "GET / HTTP/1.1\r\nX: " ^ String.make 9000 'a' ^ "\r\n\r\n" in
      assert_eq ~expected:None (Http.head_end long));

  it "should parse the request line, query and lowercase header names"
    (fun () ->
      let request =
        parsed
          "POST /rpc?token=a%2Bb&x HTTP/1.1\r\n\
           Host:  127.0.0.1:80 \r\n\
           Content-Length: 12\r\n\
           X-Ag2o-Client: 3\r\n\
           \r\n"
      in
      assert_eq ~expected:"POST" request.method_;
      assert_eq ~expected:"/rpc" request.path;
      assert_eq ~expected:"token=a%2Bb&x" request.query;
      assert_eq ~expected:(Some "127.0.0.1:80") (Http.header request "host");
      assert_eq ~expected:(Some "3") (Http.header request "x-ag2o-client");
      assert_eq ~expected:(Ok 12) (Http.content_length request);
      assert_eq ~expected:(Some "a+b")
        (Http.query_parameter request.query "token");
      assert_eq ~expected:(Some "") (Http.query_parameter request.query "x");
      assert_eq ~expected:None (Http.query_parameter request.query "y"));

  it "should reject malformed heads" (fun () ->
      List.iter
        (fun text -> require (malformed text) (String.escaped text))
        [
          "GET / HTTP/2\r\n\r\n";
          "GET http://evil/ HTTP/1.1\r\n\r\n";
          "GET  / HTTP/1.1\r\n\r\n";
          "G(T / HTTP/1.1\r\n\r\n";
          "GET / HTTP/1.1\r\nBad Name: x\r\n\r\n";
          "GET / HTTP/1.1\r\nNoColon\r\n\r\n";
          "GET / HTTP/1.1\r\nA: b\r\n folded\r\n\r\n";
          "GET / HTTP/1.1\r\nA: b\001c\r\n\r\n";
        ]);

  it "should bound the head and its fields" (fun () ->
      let fields =
        String.concat "" (List.init 65 (Printf.sprintf "X-%d: y\r\n"))
      in
      assert_eq ~expected:(Error Http.Too_large)
        (Http.parse_head ("GET / HTTP/1.1\r\n" ^ fields ^ "\r\n"));
      assert_eq ~expected:(Error Http.Too_large)
        (Http.parse_head (String.make (Http.max_head_bytes + 1) 'a')));

  it "should refuse ambiguous bodies" (fun () ->
      let length text =
        Http.content_length (parsed ("POST / HTTP/1.1\r\n" ^ text ^ "\r\n"))
      in
      assert_eq ~expected:(Ok 0) (length "");
      require
        (Result.is_error (length "Content-Length: 1\r\nContent-Length: 1\r\n"))
        "repeated";
      require (Result.is_error (length "Content-Length: -1\r\n")) "negative";
      require (Result.is_error (length "Content-Length: 1 2\r\n")) "list";
      require
        (Result.is_error (length "Content-Length: 99999999999999999\r\n"))
        "huge";
      require
        (Result.is_error (length "Transfer-Encoding: chunked\r\n"))
        "chunked";
      let request = parsed "GET / HTTP/1.1\r\nA: 1\r\nA: 2\r\n\r\n" in
      assert_eq ~expected:None (Http.header request "a"));

  it "should decode query parameters strictly" (fun () ->
      assert_eq ~expected:(Some "a b/c") (Http.query_parameter "t=a+b%2fc" "t");
      assert_eq ~expected:None (Http.query_parameter "t=%zz" "t");
      assert_eq ~expected:None (Http.query_parameter "t=%2" "t");
      assert_eq ~expected:(Some "1") (Http.query_parameter "t=1&t=2" "t"));

  it "should render responses that close the connection" (fun () ->
      assert_eq
        ~expected:
          "HTTP/1.1 404 Not Found\r\n\
           X-A: b\r\n\
           Content-Length: 2\r\n\
           Connection: close\r\n\
           \r\n\
           no"
        (Http.response ~status:404 ~headers:[ ("X-A", "b") ] "no");
      invalid_argument (fun () ->
          ignore (Http.response ~status:200 ~headers:[ ("X", "a\r\nY: b") ] ""));
      require
        (String.starts_with
           ~prefix:"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream"
           (Http.stream_head ()))
        "stream head";
      require
        (String.ends_with ~suffix:"\r\n\r\n" (Http.stream_head ()))
        "stream end");

  it "should frame every line of an event's data in its own field" (fun () ->
      assert_eq ~expected:"data: {}\n\n" (Http.event "{}");
      assert_eq ~expected:"data: a\ndata: b\ndata: \ndata: c\ndata: \n\n"
        (Http.event "a\r\nb\n\rc\n");
      assert_eq ~expected:"data: \n\n" (Http.event "");
      assert_eq ~expected:": ping\n\n" (Http.comment "ping");
      invalid_argument (fun () -> ignore (Http.comment "a\nb")));

  it "should compare secrets by value and length" (fun () ->
      require (Http.equal_secret "abc" "abc") "equal";
      require (not (Http.equal_secret "abd" "abc")) "different byte";
      require (not (Http.equal_secret "ab" "abc")) "prefix";
      require (not (Http.equal_secret "abcd" "abc")) "longer";
      require (not (Http.equal_secret "" "abc")) "empty")
