let describe, require, equal_int, equal_string, failf =
  Test.(describe, require, equal_int, equal_string, failf)

let scan, preserves_every_byte = Lex_fixture_test.(scan, preserves_every_byte)

let () =
  describe "literals" @@ fun it ->
  it "should decode quoted values and preserve their source bytes" (fun () ->
      let source =
        {| "é" "a\x1f600\&f" "span\
  \" '\o101' '\^C' '\SOH' '\xD800' |}
      in
      preserves_every_byte source;
      let tokens = scan source in
      require
        (not (Lex.has_errors tokens))
        "the quoted source has lexical errors";
      let literals =
        List.init (Lex.count tokens) Fun.id
        |> List.filter (fun index ->
               not (Lex.is_trivia (Lex.kind tokens index)))
        |> List.map (Lex.literal tokens)
      in
      match literals with
      | [
       Ok (Lex.Text a);
       Ok (Lex.Text b);
       Ok (Lex.Text c);
       Ok (Lex.Scalar d);
       Ok (Lex.Scalar e);
       Ok (Lex.Scalar f);
       Ok (Lex.Scalar g);
      ] ->
          equal_string ~expected:"é" a;
          equal_string ~expected:"a😀f" b;
          equal_string ~expected:"span" c;
          equal_int ~expected:65 d;
          equal_int ~expected:3 e;
          equal_int ~expected:1 f;
          equal_int ~expected:0xd800 g
      | _ -> failf "expected three strings and four characters");
  it "should copy UTF-8 spans between and after escapes" (fun () ->
      let ascii = String.make 37 'a' in
      let input = "\"" ^ ascii ^ "\\n猫" ^ ascii ^ "\\&😀" ^ ascii ^ "\"" in
      let expected = ascii ^ "\n猫" ^ ascii ^ "😀" ^ ascii in
      match Lex.literal (scan input) 0 with
      | Ok (Lex.Text decoded) -> equal_string ~expected decoded
      | _ -> failf "expected a string literal");
  it "should reject malformed quoted values during decoding" (fun () ->
      List.iter
        (fun text ->
          match Lex.literal (scan text) 0 with
          | Error _ -> ()
          | Ok _ -> failf "unexpectedly decoded %S" text)
        [
          {|'ab'|};
          {|'\&'|};
          {|"\q"|};
          {|'\x'|};
          {|'\x110000'|};
          {|"unfinished|};
          "\"\\nvalid-prefix\xff\"";
        ]);
  it "should decode control escapes by name and by caret notation" (fun () ->
      List.iter
        (fun (escape, expected) ->
          let tokens = scan ("'\\" ^ escape ^ "'") in
          Test.assert_eq ~expected:(Ok (Lex.Scalar expected))
            (Lex.literal tokens 0))
        [
          ("a", 7);
          ("b", 8);
          ("t", 9);
          ("v", 11);
          ("f", 12);
          ("r", 13);
          ("SP", 32);
          ("^@", 0);
          ("^_", 31);
        ]);
  it "should distinguish malformed gaps from valid quoted text" (fun () ->
      List.iter
        (fun (text, reason) ->
          match Lex.literal (scan text) 0 with
          | Error actual -> equal_string ~expected:reason actual
          | Ok _ -> failf "unexpectedly decoded %S" text)
        [
          ("\"\\ \"", "unterminated string gap");
          ("\"\\ x\"", "expected whitespace in string gap");
          ("\"\\^ \"", "unrecognized escape");
          ("\"\\^\"", "unrecognized escape");
          ("\"", "unterminated literal");
          ("word", "expected a string or character token");
        ])
