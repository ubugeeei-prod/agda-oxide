let describe, assert_eq, equal_int = Test.(describe, assert_eq, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, fail, failf = Test.(invalid_argument, fail, failf)

let () =
  describe "json" @@ fun it ->
  let rejects text =
    raises ~expected:("invalid JSON: " ^ text)
      ~matches:(function Json.Error _ -> true | _ -> false)
      (fun () -> ignore (Json.parse text))
  in

  let resource action =
    raises ~expected:"JSON resource exhaustion"
      ~matches:(function Json.Resource_exhausted -> true | _ -> false)
      action
  in

  let canonical text = Json.render (Json.parse text) in

  let decoded text =
    match Json.parse text with
    | Json.String value -> value
    | _ -> fail "expected a JSON string"
  in
  it "should parse null without a per-document heap allocation" (fun () ->
      let iterations = 100_000 in
      Test.measure_allocation "json_parse_null" ~iterations ~expected:iterations
        (fun () ->
          let mutable checksum = 0 in
          for _ = 1 to iterations do
            match Json.parse (Sys.opaque_identity "null") with
            | Json.Null -> checksum <- checksum + 1
            | _ -> fail "expected JSON null"
          done;
          checksum));
  (* Objects keep member order through parsing and rendering, and whitespace
   is allowed around every token. *)
  it "should round-trip objects with whitespace anywhere" (fun () ->
      List.iter
        (fun text -> equal_string ~expected:text (canonical text))
        [ "{\"a\":1}"; "{\"a\":1,\"b\":[true,{\"c\":null}],\"a\":\"x\"}" ];
      equal_string ~expected:"{\"a\":1,\"b\":[]}"
        (canonical " { \"a\" : 1 , \"b\" : [ ] } ");
      equal_string ~expected:"[1,[2]]" (canonical "[ 1 , [ 2 ] ]");
      equal_string ~expected:"{}" (canonical "{ }");
      List.iter
        (fun text -> equal_string ~expected:text (canonical text))
        [ "1E5"; "1e-5"; "1E+5"; "-0.5e-1" ];
      equal_string ~expected:"\"a b\\\"c\\\\d\""
        (Json.render (Json.string "a b\"c\\d")));
  it "should charge every array element and require every separator" (fun () ->
      for count = 1 to 8 do
        let values = String.concat "," (List.init count string_of_int) in
        let prefix = "[" ^ values in
        let text = prefix ^ "]" in
        let parse max_nodes = Json.parse ~max_depth:1 ~max_nodes text in
        equal_string ~expected:text (Json.render (parse (count + 1)));
        resource (fun () -> ignore (parse count));
        rejects (prefix ^ ",]");
        rejects (prefix ^ " 9]")
      done);
  it "should preserve order and duplicate keys across a wide object" (fun () ->
      let fields = List.init 49_999 (fun i -> Printf.sprintf "\"x\":%d" i) in
      let text = "{" ^ String.concat "," fields ^ "}" in
      let value = Json.parse ~max_nodes:99_999 ~max_depth:1 text in
      equal_string ~expected:text (Json.render value);
      resource (fun () -> ignore (Json.parse ~max_nodes:99_998 text)));
  it "should report the first invalid separator after a valid prefix" (fun () ->
      List.iter
        (fun (prefix, message) ->
          match Json.parse (prefix ^ "x") with
          | _ -> failf "accepted %S followed by x" prefix
          | exception Json.Error error ->
              assert_eq
                ~expected:(String.length prefix, message)
                (error.offset, error.message))
        [
          ("[1, 2, null \r\n", "expected array separator");
          ("{\"x\":0, \t\"y\" : [] ", "expected object separator");
          ("{\"x\":0, \t\"y\" ", "unexpected JSON byte");
        ]);
  it "should combine every surrogate pair into its supplementary scalar"
    (fun () ->
      (* Conformance with `pair-bounded` and `pair-injective` in json.agda:
         each pair decodes to 0x10000 + high offset * 1024 + low offset. *)
      let check high low =
        let buffer = Buffer.create 4 in
        Buffer.add_utf_8_uchar buffer
          (Uchar.of_int (0x10000 + ((high - 0xd800) lsl 10) + low - 0xdc00));
        equal_string ~expected:(Buffer.contents buffer)
          (decoded (Printf.sprintf "\"\\u%04X\\u%04x\"" high low))
      in
      for high = 0xd800 to 0xdbff do
        List.iter (check high) [ 0xdc00; 0xdc01; 0xdffe; 0xdfff ]
      done;
      for low = 0xdc00 to 0xdfff do
        check 0xd800 low;
        check 0xdbff low
      done);
  it "should write each ASCII byte as the model escapes it and read it back"
    (fun () ->
      (* Conformance with `written` and `body-written` in json.agda: the
         renderer writes the short escape or lowercase `\u00XX` the model
         chooses, and the parser returns the original bytes. *)
      let escape byte =
        match byte with
        | '"' -> "\\\""
        | '\\' -> "\\\\"
        | '\b' -> "\\b"
        | '\012' -> "\\f"
        | '\n' -> "\\n"
        | '\r' -> "\\r"
        | '\t' -> "\\t"
        | byte when Char.code byte < 32 ->
            Printf.sprintf "\\u00%x%x"
              (Char.code byte / 16)
              (Char.code byte mod 16)
        | byte -> String.make 1 byte
      in
      let check text =
        let expected =
          "\""
          ^ String.concat "" (List.of_seq (Seq.map escape (String.to_seq text)))
          ^ "\""
        in
        let rendered = Json.render (Json.string text) in
        equal_string ~expected rendered;
        equal_string ~expected:text (decoded rendered)
      in
      for first = 0 to 127 do
        for second = 0 to 127 do
          check
            (String.init 2 (fun index ->
                 Char.chr (if index = 0 then first else second)))
        done;
        let byte = String.make 1 (Char.chr first) in
        check ("é" ^ byte ^ "é");
        for lane = 0 to 7 do
          check ("λ中😀" ^ String.make lane 'a' ^ byte ^ "λ中😀");
          check ("\nλ中😀" ^ String.make lane 'b' ^ byte ^ "😀中λ")
        done
      done);
  (* Escapes keep the bytes before and between them. *)
  it "should keep the bytes around escapes" (fun () ->
      equal_string ~expected:"ab\ncd\te" (decoded "\"ab\\ncd\\te\"");
      equal_string ~expected:"\xf0\x90\x80\x80" (decoded "\"\\uD800\\uDC00\"");
      equal_string ~expected:"\xf4\x8f\xbf\xbf" (decoded "\"\\uDBFF\\uDFFF\"");
      equal_string ~expected:"\xee\x80\x80\xef\xbf\xbf"
        (decoded "\"\\uE000\\uFFFF\"");
      let failure text =
        match Json.parse text with
        | _ -> failf "accepted %s" text
        | exception Json.Error error -> error.message
      in
      List.iter
        (fun (text, message) -> equal_string ~expected:message (failure text))
        [
          ("\"\\uD800\\uDBFF\"", "expected low surrogate");
          ("\"\\uD800\\uE000\"", "expected low surrogate");
          ("\"\\uDBFF\\u0041\"", "expected low surrogate");
          ("\"\\uDFFF\"", "unpaired low surrogate");
          ("\"\\uDC00\"", "unpaired low surrogate");
          ("\"\x80\"", "invalid UTF-8 string");
        ];
      match Json.render (Json.string "\xff") with
      | _ -> fail "rendered invalid UTF-8"
      | exception Json.Error error ->
          equal_int ~expected:0 error.offset;
          equal_string ~expected:"invalid UTF-8 string" error.message);
  it "should decode and diagnose strings across word boundaries" (fun () ->
      for size = 0 to 23 do
        let prefix = String.make size 'a' in
        let start = "\"" ^ prefix in
        equal_string ~expected:(prefix ^ "\x7f") (decoded (start ^ "\x7f\""));
        equal_string
          ~expected:(prefix ^ "\nλ\"\\\x00😀\x7f")
          (decoded (start ^ "\\nλ\\\"\\\\\\u0000\\uD83D\\uDE00\x7f\""));
        List.iter
          (fun (text, offset, expected) ->
            match Json.parse text with
            | _ -> failf "accepted %S" text
            | exception Json.Error error ->
                equal_int ~expected:(size + offset) error.offset;
                equal_string ~expected error.message)
          [
            (start, 1, "unterminated string");
            (start ^ "\x1f1234567\"", 1, "unescaped control byte");
            (start ^ "\xe2\x82", 1, "invalid UTF-8 string");
            (start ^ "\\n\x80\"1234567", 3, "invalid UTF-8 string");
            (start ^ "\\n\\q\"", 5, "invalid string escape");
          ]
      done);
  it "should locate truncated and malformed Unicode escapes" (fun () ->
      List.iter
        (fun (text, offset, message) ->
          match Json.parse text with
          | _ -> failf "accepted %S" text
          | exception Json.Error error ->
              assert_eq ~expected:(offset, message) (error.offset, error.message))
        [
          ("\"\\u", 3, "truncated Unicode escape");
          ("\"\\u0", 4, "truncated Unicode escape");
          ("\"\\u123", 6, "truncated Unicode escape");
          ("\"\\u12x4\"", 5, "invalid Unicode escape");
          ("\"\\u0g\"", 4, "invalid Unicode escape");
        ]);
  (* A value costs one node and one level per container around it; an object
   member costs a node for its name too. *)
  it "should count nodes and depth per value" (fun () ->
      let parses ?max_nodes ?max_depth text =
        ignore (Json.parse ?max_nodes ?max_depth text)
      in
      let renders ?max_nodes ?max_depth ?max_bytes text =
        ignore (Json.render ?max_nodes ?max_depth ?max_bytes (Json.parse text))
      in
      parses ~max_nodes:3 "[1,2]";
      resource (fun () -> parses ~max_nodes:3 "[1,2,3]");
      parses ~max_nodes:3 "{\"x\":1}";
      List.iter
        (fun text ->
          parses ~max_depth:1 text;
          renders ~max_depth:1 text;
          resource (fun () -> parses ~max_depth:1 ("[" ^ text ^ "]"));
          resource (fun () -> renders ~max_depth:1 ("[" ^ text ^ "]")))
        [ "[0]"; "{\"a\":0}" ];
      renders ~max_depth:0 ~max_nodes:1 "null";
      renders ~max_nodes:3 "{\"a\":0}";
      resource (fun () -> renders ~max_nodes:2 "{\"a\":0}");
      renders ~max_bytes:4 "null";
      resource (fun () -> renders ~max_bytes:5 "[null]");
      resource (fun () -> ignore (Json.render ~max_bytes:2 (Json.string "ab")));
      resource (fun () ->
          ignore (Json.render ~max_bytes:6 (Json.string "\000")));
      List.iter
        (fun exercise -> invalid_argument exercise)
        [
          (fun () -> ignore (Json.parse ~max_bytes:(-1) "null"));
          (fun () -> ignore (Json.parse ~max_depth:(-1) "null"));
          (fun () -> ignore (Json.render ~max_bytes:(-1) Json.null));
          (fun () -> ignore (Json.render ~max_nodes:(-1) Json.null));
          (fun () -> ignore (Json.render ~max_depth:(-1) Json.null));
          (fun () -> ignore (Json.member ~max_fields:(-1) Json.null "x"));
        ];
      rejects "";
      match Json.parse ~max_bytes:0 "" with
      | _ -> fail "parsed nothing"
      | exception Json.Error _ -> ());
  (* Member lookup visits each field once within its budget. *)
  it "should bound member lookup per field" (fun () ->
      let fields count =
        Json.object_
          (List.init count (fun index -> (string_of_int index, Json.null)))
      in
      assert_eq ~expected:(Some Json.null)
        (Json.member ~max_fields:3 (fields 3) "2");
      resource (fun () -> ignore (Json.member ~max_fields:3 (fields 4) "9"));
      assert_eq ~expected:None (Json.member ~max_fields:0 (fields 0) "x");
      ignore (Json.member (fields 100_000) "x");
      resource (fun () -> ignore (Json.member (fields 100_001) "x")));
  it "should answer member lookups as the model settles them" (fun () ->
      (* json.agda proves Members.within and Members.beyond: within the
         budget a lookup is absent, the one value, or a duplicate; past the
         budget it never answers. *)
      let rec field_lists length =
        if length = 0 then [ [] ]
        else
          field_lists (length - 1)
          |> List.concat_map (fun rest ->
                 List.map
                   (fun name -> (name, Json.int (List.length rest)) :: rest)
                   [ "a"; "b"; "c" ])
      in
      List.concat_map field_lists [ 0; 1; 2; 3; 4 ]
      |> List.iter (fun fields ->
             for max_fields = 0 to 5 do
               let values =
                 List.filter_map
                   (fun (key, value) -> if key = "a" then Some value else None)
                   fields
               in
               let within = List.length fields <= max_fields in
               match Json.object_member ~max_fields fields "a" with
               | found ->
                   if not within then fail "answered past the budget";
                   assert_eq
                     ~expected:
                       (match values with [] -> None | v :: _ -> Some v)
                     found;
                   if List.length values > 1 then fail "resolved a duplicate"
               | exception Json.Duplicate_member _ ->
                   if within && List.length values < 2 then
                     fail "refused a unique member"
               | exception Json.Resource_exhausted ->
                   if within then fail "exhausted within the budget"
             done));
  (* The defaults admit 16 MiB, 100,000 nodes, and 128 levels. *)
  it "should accept values at the default limits and refuse larger ones"
    (fun () ->
      let size = 16 * 1024 * 1024 in
      ignore (Json.parse (String.make (size - 1) ' ' ^ "0"));
      resource (fun () -> ignore (Json.parse (String.make size ' ' ^ "0")));
      let zeros count =
        "[" ^ String.concat "," (List.init count (fun _ -> "0")) ^ "]"
      in
      let within = Json.parse (zeros 99_999) in
      ignore (Json.render within);
      resource (fun () -> ignore (Json.parse (zeros 100_000)));
      resource (fun () ->
          ignore
            (Json.render (Json.array (List.init 100_000 (fun _ -> Json.null)))));
      let nested depth = String.make depth '[' ^ "0" ^ String.make depth ']' in
      ignore (Json.render (Json.parse (nested 128)));
      resource (fun () -> ignore (Json.parse (nested 129)));
      let rec deep depth =
        if depth = 0 then Json.null else Json.array [ deep (depth - 1) ]
      in
      resource (fun () -> ignore (Json.render (deep 129)));
      let large = Json.string (String.make (size - 2) 'x') in
      ignore (Json.render large);
      resource (fun () ->
          ignore (Json.render (Json.string (String.make (size - 1) 'x')))));
  it "should locate the first missing or mismatched literal byte" (fun () ->
      List.iter
        (fun literal ->
          for length = 1 to String.length literal - 1 do
            let prefix = "[0, " ^ String.sub literal 0 length in
            List.iter
              (fun suffix ->
                match Json.parse (prefix ^ suffix) with
                | _ -> failf "accepted %S" (prefix ^ suffix)
                | exception Json.Error error ->
                    assert_eq
                      ~expected:(String.length prefix, "unexpected JSON byte")
                      (error.offset, error.message))
              [ ""; "]"; "\000" ]
          done)
        [ "null"; "true"; "false" ]);
  it "should parse each single digit without allocating a fresh number"
    (fun () ->
      let inputs = Array.init 10 string_of_int in
      let iterations = 100_000 in
      Test.measure_allocation "json_parse_digit" ~iterations
        ~expected:iterations (fun () ->
          let mutable checksum = 0 in
          for index = 1 to iterations do
            let input = inputs.(index mod 10) in
            match Json.parse (Sys.opaque_identity input) with
            | Json.Number text when String.equal text input ->
                checksum <- checksum + 1
            | _ -> fail "changed a digit"
          done;
          checksum));
  it "should preserve exact numeric spans at the byte and node limits"
    (fun () ->
      let text = "[-0,1,9,0.0,1e0,-123." ^ String.make 8192 '4' ^ "E+0005]" in
      let length = String.length text in
      let parse max_bytes max_nodes =
        Json.parse ~max_bytes ~max_nodes ~max_depth:1 text
      in
      equal_string ~expected:text (Json.render (parse length 7));
      resource (fun () -> ignore (parse (length - 1) 7));
      resource (fun () -> ignore (parse length 6)));
  it "should report the first missing digit without swallowing a separator"
    (fun () ->
      List.iter
        (fun (text, offset, message) ->
          match Json.parse text with
          | _ -> failf "accepted %S" text
          | exception Json.Error error ->
              assert_eq ~expected:(offset, message) (error.offset, error.message))
        [
          ("-", 1, "expected number");
          ("[-,0]", 2, "expected number");
          ("[1.]", 3, "expected decimal digit");
          ("1e", 2, "expected decimal digit");
          ("-0.0E+", 6, "expected decimal digit");
          ("[9e-,0]", 4, "expected decimal digit");
          ("[-01]", 3, "expected array separator");
        ]);
  it "should round-trip scalars and number lexemes" (fun () ->
      List.iter
        (fun text ->
          equal_string ~expected:text (Json.render (Json.parse text)))
        [
          "null";
          "true";
          "false";
          "0";
          "-0";
          "1.25e+300";
          "123456789012345678901234567890";
          "[]";
          "{}";
          "[null,true,{},[1,-2]]";
        ];
      equal_string ~expected:"[1,2]"
        (Json.render (Json.parse " \r\n [ 1, 2 ]\t"));
      equal_int ~expected:min_int (Option.get (Json.integer (Json.int min_int)));
      equal_int ~expected:max_int (Option.get (Json.integer (Json.int max_int)));
      List.iter
        (fun text ->
          if Json.integer (Json.parse text) <> None then failf "rounded %s" text)
        [ "1.0"; "1e0"; "123456789012345678901234567890" ]);
  it "should read exactly the integer lexemes in the machine range" (fun () ->
      (* json.agda proves Integers.short-lexeme, integer-in-range, and
         integer-out-of-range: the 20-byte guard never refuses an in-range
         integer, and every integral lexeme reads as int_of_string_opt. *)
      equal_int ~expected:20 (String.length (string_of_int min_int));
      List.iter
        (fun value ->
          assert_eq ~expected:(Some value)
            (Json.integer (Json.parse (string_of_int value))))
        [ min_int; min_int + 1; -1; 0; 1; max_int - 1; max_int ];
      assert_eq ~expected:(Some 0) (Json.integer (Json.parse "-0"));
      List.iter
        (fun text -> assert_eq ~expected:None (Json.integer (Json.parse text)))
        [
          "4611686018427387904";
          "-4611686018427387905";
          "10000000000000000000";
          "-10000000000000000000";
          "1.5";
          "-0e0";
        ]);
  it "should decode Unicode and every control in strings" (fun () ->
      let text = "a\000\b\012\n\r\t\"\\/λ😀" in
      equal_string
        ~expected:(Json.render (Json.string text))
        (Json.render
           (Json.parse "\"a\\u0000\\b\\f\\n\\r\\t\\\"\\\\\\/λ\\uD83D\\uDE00\""));
      for scalar = 0 to 255 do
        let text =
          if scalar < 128 then String.make 1 (Char.chr scalar)
          else "λ" ^ string_of_int scalar
        in
        match Json.parse (Json.render (Json.string text)) with
        | Json.String actual -> equal_string ~expected:text actual
        | _ -> failf "lost string value"
      done;
      List.iter rejects
        [
          "\"\\uD800\"";
          "\"\\uDC00\"";
          "\"\\uD800\\u0041\"";
          "\"\\u12xz\"";
          "\"\\x00\"";
          "\"\xff\"";
          "\"\xed\xa0\x80\"";
          "\"\n\"";
          "\"\\";
          "\"unterminated";
        ];
      raises ~expected:"invalid UTF-8 output"
        ~matches:(function Json.Error _ -> true | _ -> false)
        (fun () -> ignore (Json.render (Json.string "\xff"))));
  it "should never turn invalid grammar into a value" (fun () ->
      List.iter rejects
        [
          "";
          "nul";
          "True";
          "+1";
          "01";
          "-01";
          "1.";
          ".1";
          "1e";
          "1e+";
          "NaN";
          "[1,]";
          "{\"x\":1,}";
          "{x:1}";
          "[";
          "{";
          "null false";
          "[1 2]";
          "{\"x\" 1}";
          "\239\187\191null";
          "\000";
        ];
      List.iter rejects [ "null\000"; "[\000]"; "\011null"; "\012null" ]);
  it "should make duplicate decoded member names explicit" (fun () ->
      let value = Json.parse "{\"x\":1,\"\\u0078\":2,\"other\":3}" in
      raises ~expected:"duplicate decoded member"
        ~matches:(function Json.Duplicate_member "x" -> true | _ -> false)
        (fun () -> ignore (Json.member value "x"));
      equal_int ~expected:3
        (Option.get (Json.integer (Option.get (Json.member value "other"))));
      if Json.member value "missing" <> None then failf "invented member";
      resource (fun () -> ignore (Json.member ~max_fields:2 value "other")));
  it "should charge both quotes and every escape before writing" (fun () ->
      List.iter
        (fun (text, escaped) ->
          let expected = "{\"" ^ escaped ^ "\":\"" ^ escaped ^ "\"}" in
          let value = Json.object_ [ (text, Json.string text) ] in
          let length = String.length expected in
          for max_bytes = 0 to length - 1 do
            resource (fun () -> ignore (Json.render ~max_bytes value))
          done;
          equal_string ~expected (Json.render ~max_bytes:length value))
        [
          ("", "");
          ("abc", "abc");
          ("position", "position");
          ("λ😀\t\"\\", "λ😀\\t\\\"\\\\");
          ("\000\n\031", "\\u0000\\n\\u001f");
        ]);
  it "should copy short spans at every byte alignment between escapes"
    (fun () ->
      List.iter
        (fun span ->
          for lane = 0 to 7 do
            let prefix = String.make lane 'x' in
            let text = prefix ^ "\n" ^ span ^ "\t" in
            let expected = "\"" ^ prefix ^ "\\n" ^ span ^ "\\t\"" in
            equal_string ~expected (Json.render (Json.string text));
            equal_string ~expected:text (decoded expected)
          done)
        [ "a"; "λ"; "xyz"; "😀"; "abcdefg"; "λ😀λ"; "abcdefghi" ]);
  it "should render mixed strings at the exact escaped byte limit" (fun () ->
      for size = 0 to 23 do
        let prefix = String.make size 'a' in
        let text = prefix ^ "λ中😀\n" ^ prefix ^ "\031\"\\" in
        let escaped = prefix ^ "λ中😀\\n" ^ prefix ^ "\\u001f\\\"\\\\" in
        let value = Json.object_ [ (text, Json.string text) ] in
        let expected = "{\"" ^ escaped ^ "\":\"" ^ escaped ^ "\"}" in
        let length = String.length expected in
        equal_string ~expected (Json.render ~max_bytes:length value);
        resource (fun () -> ignore (Json.render ~max_bytes:(length - 1) value))
      done);
  it "should locate the first malformed UTF-8 sequence within a key or value"
    (fun () ->
      let check prefix malformed =
        let text = prefix ^ malformed in
        let invalid field =
          let value =
            Json.array [ Json.string "λ\n"; Json.object_ [ field ] ]
          in
          match Json.render value with
          | _ -> failf "rendered invalid UTF-8 in %S" text
          | exception Json.Error error ->
              equal_int ~expected:(String.length prefix) error.offset;
              equal_string ~expected:"invalid UTF-8 string" error.message
        in
        invalid ("message", Json.string text);
        invalid (text, Json.null)
      in
      List.iter
        (fun prefix ->
          List.iter (check prefix)
            [
              "\x80\xff";
              "\xc0\x80";
              "\xed\xa0\x80";
              "\xf4\x90\x80\x80";
              "\xf0\x90";
            ])
        [ ""; "name"; "λ😀\n\"\\unknown "; String.make 33 'a' ]);
  it "should keep UTF-8 errors in traversal order with resource failures"
    (fun () ->
      let prefix = "first\n" ^ String.make 32 'a' in
      let malformed = prefix ^ "\xf0\x90" in
      let invalid value max_bytes =
        match Json.render ~max_bytes value with
        | _ -> fail "accepted invalid UTF-8"
        | exception Json.Error error ->
            assert_eq
              ~expected:(String.length prefix, "invalid UTF-8 string")
              (error.offset, error.message)
      in
      invalid (Json.string malformed) 0;
      let value = Json.object_ [ (malformed, Json.null) ] in
      invalid value 1;
      resource (fun () -> ignore (Json.render ~max_bytes:0 value));
      resource (fun () -> ignore (Json.render ~max_nodes:1 value));
      invalid_argument (fun () -> ignore (Json.render ~max_bytes:max_int value)));
  it "should bound rendering allocation by the output plus fixed overhead"
    (fun () ->
      let item = Json.object_ [ ("x", Json.string "λ\n") ] in
      let value = Json.array (List.init 8192 (fun _ -> item)) in
      let expected = 1 + (8192 * String.length "{\"x\":\"λ\\n\"},") in
      Gc.full_major ();
      let before = Gc.allocated_bytes () in
      let rendered = Json.render (Sys.opaque_identity value) in
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected (String.length rendered);
      if allocated > float_of_int (expected + 1024) then
        failf "rendering %d bytes allocated %.0f bytes" expected allocated);
  it "should budget parsing and output independently" (fun () ->
      resource (fun () -> ignore (Json.parse ~max_bytes:3 "null"));
      resource (fun () -> ignore (Json.parse ~max_nodes:0 "null"));
      resource (fun () -> ignore (Json.parse ~max_nodes:2 "{\"x\":1}"));
      resource (fun () -> ignore (Json.parse ~max_depth:2 "[[[0]]]"));
      ignore (Json.parse ~max_bytes:4 ~max_nodes:1 ~max_depth:0 "null");
      let nested = Json.parse "[[[0]]]" in
      resource (fun () -> ignore (Json.render ~max_depth:2 nested));
      resource (fun () -> ignore (Json.render ~max_nodes:2 nested));
      resource (fun () -> ignore (Json.render ~max_bytes:3 Json.null));
      resource (fun () ->
          ignore (Json.render ~max_bytes:7 (Json.string "\000")));
      equal_string ~expected:"\"\\u0000\""
        (Json.render ~max_bytes:8 (Json.string "\000"));
      invalid_argument (fun () -> ignore (Json.parse ~max_nodes:(-1) "null")));
  it "should contain prefixes and arbitrary bytes within the parser" (fun () ->
      List.iter
        (fun text ->
          for length = 0 to String.length text - 1 do
            rejects (String.sub text 0 length)
          done)
        [ "\"λ😀\""; "\"\\uD83D\\uDE00\""; "{\"x\":[true,false,null]}" ];
      let random = Random.State.make [| 0x8259 |] in
      for _ = 1 to 5000 do
        let text =
          String.init (Random.State.int random 64) (fun _ ->
              Char.chr (Random.State.int random 256))
        in
        try
          let value = Json.parse text in
          let canonical = Json.render value in
          equal_string ~expected:canonical (Json.render (Json.parse canonical))
        with Json.Error _ -> ()
      done)
