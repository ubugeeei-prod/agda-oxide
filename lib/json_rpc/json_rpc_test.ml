let describe, require, equal_int = Test.(describe, require, equal_int)
let assert_eq, equal_string, raises = Test.(assert_eq, equal_string, raises)

let () =
  describe "json_rpc" @@ fun it ->
  let with_input text action =
    let position = ref 0 in
    let remaining () = String.length text - !position in
    let next_byte () =
      if remaining () = 0 then raise End_of_file;
      let byte = text.[!position] in
      incr position;
      byte
    in
    let read ?max_bytes () =
      Option.map
        (fun length ->
          require (length <= remaining ()) "incomplete test body";
          let body = String.sub text !position length in
          position := !position + length;
          body)
        (Json_rpc.read_length ?max_bytes next_byte)
    in
    action read
  in
  let read ?max_bytes text = with_input text (fun read -> read ?max_bytes ()) in

  let fails_with message ?max_bytes text =
    raises ~expected:message
      ~matches:(function
        | Json_rpc.Framing_error actual -> String.equal actual message
        | _ -> false)
      (fun () -> ignore (read ?max_bytes text))
  in

  let negative message exercise =
    raises ~expected:message
      ~matches:(function
        | Invalid_argument actual -> String.equal actual message | _ -> false)
      exercise
  in

  let framed headers body = String.concat "" headers ^ "\r\n" ^ body in
  it "should charge both line endings against the 8192-byte header limit"
    (fun () ->
      let header size =
        let tail = "\r\nContent-Length: 1\r\n\r\n" in
        "X:" ^ String.make (size - 2 - String.length tail) 'x' ^ tail
      in
      let frame = header 8192 in
      equal_string ~expected:"0" (Option.get (read (frame ^ "0")));
      fails_with "truncated message header" (String.sub frame 0 8191);
      fails_with "message header byte budget exhausted"
        (String.sub (header 8193) 0 8192);
      fails_with "message header byte budget exhausted" (header 8193);
      fails_with "message header byte budget exhausted" (header 8194));
  it "should admit 32 header fields and refuse the 33rd" (fun () ->
      (* json_rpc.agda proves Headers.read-length-within: the field loop
         stops at 32 fields, and no outcome reads past the byte budget. *)
      let fields count =
        List.init (count - 1) (fun index -> Printf.sprintf "X-%d: y\r\n" index)
        @ [ "Content-Length: 1\r\n" ]
      in
      equal_string ~expected:"0" (Option.get (read (framed (fields 32) "0")));
      fails_with "message header field budget exhausted"
        (framed (fields 33) "0"));
  it "should read short fields after a long line without using stale bytes"
    (fun () ->
      List.iter
        (fun size ->
          let extension = "X:" ^ String.make (size - 2) 'x' ^ "\r\n" in
          let length = "CoNtEnT-lEnGtH:\t 0001 \t\r\n" in
          let padded =
            "Content-Length: " ^ String.make (size - 17) '0' ^ "1\r\n"
          in
          equal_string ~expected:"0" (Option.get (read (framed [ padded ] "0")));
          equal_string ~expected:"0"
            (Option.get (read (framed [ extension; length ] "0")));
          fails_with "invalid message header field"
            (framed [ extension; "X\r\n"; length ] "0");
          fails_with "duplicate Content-Length"
            (framed [ extension; length; "Content-Length: -1\r\n" ] "0"))
        [ 95; 96; 97; 1023; 1024; 1025; 4096 ]);
  it "should avoid allocating frame storage at a clean EOF" (fun () ->
      let eof () = raise End_of_file in
      let iterations = 100_000 in
      Test.measure_allocation "json_rpc_clean_eof" ~iterations
        ~expected:iterations (fun () ->
          let mutable count = 0 in
          for _ = 1 to iterations do
            if Json_rpc.read_length eof = None then count <- count + 1
          done;
          count));
  it "should format every decimal width without padding or overflow" (fun () ->
      let check n =
        let expected = Printf.sprintf "Content-Length: %d\r\n\r\n" n in
        equal_string ~expected (Json_rpc.frame_header ~max_bytes:max_int n)
      in
      let rec powers n =
        check (n - 1);
        check n;
        check (n + 1);
        if n <= max_int / 10 then powers (n * 10)
      in
      powers 1;
      check max_int);
  it "should preserve Unicode byte lengths and frame boundaries" (fun () ->
      with_input "Content-Length: 6\r\n\r\nλ😀Content-Length: 0\r\n\r\n"
        (fun read ->
          equal_string ~expected:"λ😀" (Option.get (read ()));
          equal_string ~expected:"" (Option.get (read ()));
          assert_eq ~expected:None (read ()));
      with_input
        "content-length: 4\r\n\
         Content-Type: application/vscode-jsonrpc; charset=utf8\r\n\
         \r\n\
         null" (fun read ->
          equal_string ~expected:"null" (Option.get (read ()))));
  it "should reject malformed, truncated, and ambiguous frames" (fun () ->
      let rejects text =
        raises ~expected:"invalid message framing"
          ~matches:(function Json_rpc.Framing_error _ -> true | _ -> false)
          (fun () -> with_input text (fun read -> ignore (read ())))
      in
      List.iter rejects
        [
          "\n";
          "Content-Length: 1\n\n0";
          "\r\n";
          "Content-Length: -1\r\n\r\n";
          "Content-Length: +1\r\n\r\n";
          "Content-Length: 1.0\r\n\r\n";
          "Content-Length: 1\r\ncontent-length: 1\r\n\r\n0";
          "Content-Length: 99999999999999999999999999999\r\n\r\n";
          "Content-Length: 1\r\n\
           Content-Type: application/vscode-jsonrpc; charset=utf-16\r\n\
           \r\n\
           0";
          "Content-Length:\r4\r\n\r\nnull";
          "X: " ^ String.make 8192 'a';
        ];
      let frame = "Content-Length: 4\r\n\r\n" in
      for length = 1 to String.length frame - 1 do
        rejects (String.sub frame 0 length)
      done;
      rejects (String.concat "" (List.init 33 (fun _ -> "X: y\r\n")) ^ "\r\n"));
  it "should count bytes against input and output quotas" (fun () ->
      with_input "Content-Length: 4\r\n\r\nnull" (fun read ->
          raises ~expected:"body cap before allocation"
            ~matches:(function Json_rpc.Framing_error _ -> true | _ -> false)
            (fun () -> ignore (read ~max_bytes:3 ())));
      equal_string ~expected:"Content-Length: 6\r\n\r\n"
        (Json_rpc.frame_header (String.length "λ😀")));
  (* A charset may be quoted only as a whole. *)
  it "should unwrap quoted charsets whole" (fun () ->
      let content_type value =
        framed
          [
            "Content-Length: 1\r\n";
            "Content-Type: text/x; charset=" ^ value ^ "\r\n";
          ]
          "0"
      in
      List.iter
        (fun value ->
          equal_string ~expected:"0" (Option.get (read (content_type value))))
        [ "\"utf-8\""; "utf8"; " \"UTF8\" " ];
      List.iter
        (fun value ->
          fails_with "unsupported message character encoding"
            (content_type value))
        [ "\""; "\"\""; "\"utf-8"; "utf-8\""; "xutf-8\""; "\"utf-16\"" ];
      fails_with "duplicate Content-Type"
        (framed
           [
             "Content-Length: 1\r\n";
             "Content-Type: text/x\r\n";
             "Content-Type: text/x\r\n";
           ]
           "0"));
  it "should ignore extension parameters in the Content-Type header" (fun () ->
      equal_string ~expected:"0"
        (Option.get
           (read
              (framed
                 [
                   "Content-Length: 1\r\n";
                   "Content-Type: application/vscode-jsonrpc; extension=value; \
                    charset=utf-8\r\n";
                 ]
                 "0"))));
  (* Header lines end in CRLF, keep tabs and visible ASCII, and refuse every
   other control or non-ASCII byte. *)
  it "should accept only visible ASCII or tab in headers" (fun () ->
      equal_string ~expected:"0"
        (Option.get
           (read (framed [ "Content-Length: 1\r\n"; "X:\t~\r\n" ] "0")));
      fails_with "bare carriage return in message header"
        (framed [ "\rX: y\r\n"; "Content-Length: 1\r\n" ] "0");
      fails_with "message headers require CRLF" "Content-Length: 1\n\r\n0";
      List.iter
        (fun byte ->
          fails_with "invalid message header byte"
            (framed [ "Content-Length: 1\r\n"; "X: " ^ byte ^ "\r\n" ] "0"))
        [ "\x7f"; "\x80"; "\x1f" ];
      equal_string ~expected:"0"
        (Option.get (read (framed [ "X:y\r\n"; "Content-Length: 1\r\n" ] "0")));
      fails_with "invalid message header field" (framed [ ":y\r\n" ] ""));
  (* Every decimal digit counts, and the budget admits exactly its own size. *)
  it "should read decimal content lengths within the budget" (fun () ->
      equal_string ~expected:"123456789"
        (Option.get (read "Content-Length: 9\r\n\r\n123456789"));
      fails_with "invalid Content-Length" "Content-Length: 1:\r\n\r\n0";
      fails_with "invalid Content-Length" "Content-Length: 1a\r\n\r\n0";
      fails_with "empty Content-Length" "Content-Length: \r\n\r\n";
      let body = String.make 100 'x' in
      equal_string ~expected:body
        (Option.get
           (read ~max_bytes:100 ("Content-Length: 100\r\n\r\n" ^ body)));
      List.iter
        (fun length ->
          fails_with "message body byte budget exhausted" ~max_bytes:100
            ("Content-Length: " ^ length ^ "\r\n\r\n"))
        [ "101"; "110"; "1000" ];
      equal_string ~expected:""
        (Option.get (read ~max_bytes:0 "Content-Length: 0\r\n\r\n"));
      negative "Json_rpc.read_length: negative limit" (fun () ->
          ignore (read ~max_bytes:(-1) "")));
  it "should admit exactly the lengths within every small budget" (fun () ->
      (* Conformance with `read-sound` and `read-complete` in json_rpc.agda:
         the digit guard accepts a value, with or without leading zeros, iff
         it is at most the budget. The last case reaches max_int. *)
      let length ~max_bytes digits =
        let text = "Content-Length: " ^ digits ^ "\r\n\r\n" in
        let position = ref 0 in
        let next_byte () =
          let byte = text.[!position] in
          incr position;
          byte
        in
        match Json_rpc.read_length ~max_bytes next_byte with
        | Some length -> `Length length
        | None -> `End
        | exception Json_rpc.Framing_error message -> `Error message
      in
      let exhausted = `Error "message body byte budget exhausted" in
      let show = function
        | `Length length -> "length " ^ string_of_int length
        | `End -> "end of input"
        | `Error message -> "error: " ^ message
      in
      let check ~max_bytes value digits =
        let expected =
          if value <= max_bytes then `Length value else exhausted
        in
        assert_eq ~show ~expected (length ~max_bytes digits)
      in
      for max_bytes = 0 to 120 do
        for value = 0 to 130 do
          check ~max_bytes value (string_of_int value);
          check ~max_bytes value ("00" ^ string_of_int value)
        done
      done;
      check ~max_bytes:max_int max_int (string_of_int max_int);
      assert_eq ~show ~expected:exhausted
        (length ~max_bytes:max_int (string_of_int max_int ^ "0")));
  (* A frame may carry 32 header fields and no more. *)
  it "should accept at most 32 header fields per frame" (fun () ->
      let fields count = List.init count (fun _ -> "X: y\r\n") in
      equal_string ~expected:"0"
        (Option.get (read (framed ("Content-Length: 1\r\n" :: fields 31) "0")));
      fails_with "message header field budget exhausted"
        (framed ("Content-Length: 1\r\n" :: fields 32) "0"));
  (* Both directions admit 16 MiB by default; writing checks its own limit. *)
  it "should default the body budget to 16 MiB" (fun () ->
      let size = 16 * 1024 * 1024 in
      let body = String.make size 'x' in
      equal_int ~expected:size
        (String.length
           (Option.get
              (read (Printf.sprintf "Content-Length: %d\r\n\r\n%s" size body))));
      fails_with "message body byte budget exhausted"
        (Printf.sprintf "Content-Length: %d\r\n\r\n" (size + 1));
      let exhausted max_bytes length =
        raises ~expected:"message body byte budget exhausted"
          ~matches:(function
            | Json_rpc.Framing_error message ->
                String.equal message "message body byte budget exhausted"
            | _ -> false)
          (fun () -> ignore (Json_rpc.frame_header ?max_bytes length))
      in
      equal_string
        ~expected:(Printf.sprintf "Content-Length: %d\r\n\r\n" size)
        (Json_rpc.frame_header size);
      exhausted None (size + 1);
      equal_string ~expected:"Content-Length: 1\r\n\r\n"
        (Json_rpc.frame_header ~max_bytes:1 1);
      equal_string ~expected:"Content-Length: 0\r\n\r\n"
        (Json_rpc.frame_header ~max_bytes:0 0);
      exhausted (Some 0) 1;
      negative "Json_rpc.frame_header: negative limit" (fun () ->
          ignore (Json_rpc.frame_header ~max_bytes:(-1) 0));
      negative "Json_rpc.frame_header: negative length" (fun () ->
          ignore (Json_rpc.frame_header (-1))));
  it "should preserve arbitrary numeric IDs in envelopes" (fun () ->
      let text =
        "{\"jsonrpc\":\"2.0\",\"id\":123456789012345678901234567890,\"method\":\"hello\"}"
      in
      let request = Json_rpc.request (Json.parse text) in
      equal_string ~expected:"hello" request.method_;
      let response = Json_rpc.response ~id:(Option.get request.id) Json.null in
      equal_string ~expected:"123456789012345678901234567890"
        (Json.render (Option.get (Json.member response "id"))));
  it "should keep a null ID distinct from an absent ID in any field order"
    (fun () ->
      let decode text = Json_rpc.request (Json.parse text) in
      let request =
        decode
          {|{"params":[],"id":null,"ID":1,"method":"","Method":"x","jsonrpc":"2.0","ID":2}|}
      in
      assert_eq ~expected:(Some Json.null) request.id;
      equal_string ~expected:"" request.method_;
      assert_eq ~expected:(Some (Json.array [])) request.params;
      let note = decode {|{"method":"m","params":{},"jsonrpc":"2.0"}|} in
      assert_eq ~expected:None note.id;
      assert_eq ~expected:(Some (Json.object_ [])) note.params);
  it "should reject duplicate envelope fields after decoding their names"
    (fun () ->
      let start = {|{"jsonrpc":"2.0","method":"m","params":[],"id":null,|} in
      List.iter
        (fun duplicate ->
          let value = Json.parse (start ^ duplicate ^ "}") in
          raises ~expected:"duplicate request field"
            ~matches:(function Json_rpc.Invalid_request -> true | _ -> false)
            (fun () -> ignore (Json_rpc.request value)))
        [
          {|"json\u0072pc":"2.0"|};
          {|"m\u0065thod":"m"|};
          {|"par\u0061ms":[]|};
          {|"\u0069d":null|};
        ]);
  it "should apply the version lookup budget before checking other fields"
    (fun () ->
      let version = ("jsonrpc", Json.string "2.0") in
      let method_ = ("method", Json.string "m") in
      let extensions = List.init 99_998 (fun _ -> ("x", Json.null)) in
      let read fields = Json_rpc.request (Json.object_ fields) in
      let request = read (version :: method_ :: extensions) in
      equal_string ~expected:"m" request.method_;
      raises ~expected:"field limit"
        ~matches:(function Json.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (read (version :: method_ :: method_ :: extensions)));
      raises ~expected:"duplicate version"
        ~matches:(function Json_rpc.Invalid_request -> true | _ -> false)
        (fun () -> ignore (read (version :: version :: method_ :: extensions))));
  it "should keep notifications, calls, and invalid requests distinct"
    (fun () ->
      let note =
        Json_rpc.request
          (Json_rpc.notification ~method_:"hello" (Json.object_ []))
      in
      assert_eq ~expected:None note.id;
      let call =
        Json_rpc.request
          (Json_rpc.call ~id:(Json.int 7) ~method_:"hello" (Json.array []))
      in
      assert_eq ~expected:(Some (Json.int 7)) call.id;
      equal_string ~expected:"hello" call.method_;
      List.iter
        (fun text ->
          raises ~expected:"invalid JSON-RPC request"
            ~matches:(function Json_rpc.Invalid_request -> true | _ -> false)
            (fun () -> ignore (Json_rpc.request (Json.parse text))))
        [
          "[]";
          "{}";
          "{\"jsonrpc\":\"1.0\",\"method\":\"x\"}";
          "{\"jsonrpc\":\"2.0\",\"id\":7,\"result\":null}";
          "{\"jsonrpc\":\"2.0\",\"method\":null}";
          "{\"jsonrpc\":\"2.0\",\"method\":\"x\",\"id\":true}";
          "{\"jsonrpc\":\"2.0\",\"method\":\"x\",\"method\":\"y\"}";
          "{\"jsonrpc\":\"2.0\",\"method\":\"x\",\"params\":null}";
        ]);
  it "should refuse unstructured parameters in outgoing messages" (fun () ->
      List.iter
        (fun params ->
          Test.invalid_argument (fun () ->
              ignore (Json_rpc.call ~id:(Json.int 1) ~method_:"x" params));
          Test.invalid_argument (fun () ->
              ignore (Json_rpc.notification ~method_:"x" params)))
        [ Json.null; Json.int 1; Json.string "x" ])
