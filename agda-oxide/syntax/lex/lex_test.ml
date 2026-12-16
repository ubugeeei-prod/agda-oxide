let describe, require, assert_eq = Test.(describe, require, assert_eq)
let equal_int = Test.equal_int
let equal_string, raises = Test.(equal_string, raises)
let failf = Test.failf

let () =
  describe "lex" @@ fun it ->
  let scan, significant, preserves_every_byte =
    Lex_fixture_test.(scan, significant, preserves_every_byte)
  in
  let literate path text =
    let tokens = Lex.scan_literate ~path (Source.of_string text) in
    let store = Tree.create_store ~capacity:0 in
    equal_string ~expected:text (Tree.to_string (Lex.tree store tokens));
    tokens
  in
  it "should select the supported suffix and preserve ordinary scanning"
    (fun () ->
      List.iter
        (fun suffix ->
          assert_eq ~expected:(Some suffix)
            (Lex.source_suffix ("Demo" ^ suffix)))
        Lex.source_suffixes;
      assert_eq ~expected:None (Lex.source_suffix "Demo.lagda.org");
      let text = "-- test\nmodule M where" in
      assert_eq
        ~expected:(significant (scan text))
        (significant (literate "Demo.agda" text)));
  it "should keep Markdown positions across prose and other languages"
    (fun () ->
      let tokens =
        literate "Demo.lagda.md"
          "α\r\n\
           ```text-1\r\n\
           ```agda\r\n\
           bad\r\n\
           ```\r\n\
           <!-- ```agda \r\n\
          \  module M where\r\n\
           \t```\r\n\
           more\r\n\
           ```\r\n\
           x = 123\r\n\
           ```\r\n"
      in
      require (not (Lex.has_errors tokens)) "valid Markdown";
      assert_eq
        ~expected:[ "module"; "M"; "where"; "x"; "="; "123" ]
        (significant tokens);
      let find word =
        List.init (Lex.count tokens) Fun.id
        |> List.find (fun i -> Lex.matches tokens i word)
      in
      equal_int ~expected:7 (Lex.line tokens (find "module"));
      equal_int ~expected:3 (Lex.column tokens (find "module"));
      equal_int ~expected:11 (Lex.line tokens (find "x"));
      equal_int ~expected:123 (Lex.natural tokens (find "123"));
      assert_eq ~expected:Lex.Newline (Lex.kind tokens (Lex.count tokens - 1));
      equal_int ~expected:13 (Lex.line tokens (Lex.count tokens)));
  it "should keep tilde lines as prose without hiding real Markdown code"
    (fun () ->
      let tokens =
        literate "M.lagda.md"
          "  ~~~{.quiver .attach-around}\n\
           \\begin{tikzcd}\n\
           ~~~\n\
           ```agda\n\
           module M where\n\
           ```\n\
           ~~~agda\n\
           hidden = missing\n\
           ```agda\n\
           x = hidden\n\
           ```\n\
           ~~~\n"
      in
      require (not (Lex.has_errors tokens)) "tilde prose";
      assert_eq
        ~expected:[ "module"; "M"; "where"; "x"; "="; "hidden" ]
        (significant tokens);
      let bad = literate "M.lagda.md" "~~~{.quiver}\n~~~\n```agda\n{-\n```" in
      assert_eq ~expected:Lex.Unterminated_comment
        (List.hd (Lex.diagnostics bad)).error);
  it "should scan a final Agda code block through the last byte" (fun () ->
      List.iter
        (fun (path, prefix) ->
          List.iter
            (fun ending ->
              let tokens = literate path (prefix ^ "x = 12" ^ ending) in
              require (not (Lex.has_errors tokens)) path;
              assert_eq
                ~expected:[ "module"; "M"; "where"; "x"; "="; "12" ]
                (significant tokens))
            [ ""; "\n"; "\r\n" ];
          let bad = literate path (prefix ^ "{-") in
          assert_eq ~expected:Lex.Unterminated_comment
            (List.hd (Lex.diagnostics bad)).error)
        [
          ("M.lagda.md", "```agda\nmodule M where\n```\nnotes\n```\n");
          ("M.lagda", "\\begin{code}\nmodule M where\n");
          ("M.lagda.tex", "\\end{code}\n\\begin{code}\nmodule M where\n");
        ]);
  it "should honor TeX escapes, comments and code boundaries" (fun () ->
      List.iter
        (fun path ->
          let tokens =
            literate path
              "% \\begin{code}\n\
               \\\\begin{code}\n\
               \\% \\begin{code}[hide]\n\
               module M where\n\
              \  \\end{code} text\n\
               \\end{code} prose\n\
               \\begin{code}\n\
               {- multi\n\
               line -} x = 0\n\
               \\end{code}"
          in
          require (not (Lex.has_errors tokens)) "valid TeX";
          assert_eq
            ~expected:[ "module"; "M"; "where"; "x"; "="; "0" ]
            (significant tokens))
        [ "M.lagda"; "M.lagda.tex" ]);
  it "should reject missing code and malformed or unsupported layers" (fun () ->
      List.iter
        (fun (path, text) ->
          let tokens = literate path text in
          require
            (List.exists
               (fun (d : Lex.diagnostic) -> d.error = Lex.Invalid_literate)
               (Lex.diagnostics tokens))
            "expected a literate diagnostic")
        [
          ("M.lagda", "");
          ("M.lagda.tex", "plain text");
          ("M.lagda", "\\begin{code}\n-- comment");
          ("M.lagda.tex", "\\begin{code}");
          ("M.lagda.md", "```agda\n-- comment\n```");
          ("M.lagda.md", "```agda\n-- comment");
          ("M.lagda.md", "```agda");
          ("M.lagda.md", "~~~agda\nmodule M where\n~~~");
          ("M.lagda.md", "```agda\nx\n```\n~~~{.quiver}```agda\ny\n```");
          ("M.lagda.md", "```other\nx\n```");
          ("M.lagda.md", "```\nx\n```\n```other");
          ("M.lagda.md", "```\nx\n```\n``` agda\nbad\n```");
          ("M.lagda.md", "```\nx\n```\n\012");
          ("M.lagda.md", "```\nx\n```\n\xe2\x80\xa8");
          ("M.lagda.md", "```\nx\n{-\n```\n-}\n");
          ("M.lagda.org", "module M where");
        ];
      let tokens = literate "M.lagda.md" "\xff\n```\nx\n```" in
      assert_eq ~expected:Lex.Invalid_utf8
        (List.hd (Lex.diagnostics tokens)).error);
  it
    "should apply byte, token, nesting and diagnostic limits to literate inputs"
    (fun () ->
      let source = Source.of_string "prose\n```\n{- -} x\n```" in
      let check = Lex.scan_literate ~path:"M.lagda.md" in
      let exhausted expected run =
        raises ~expected:"lex resource exhaustion"
          ~matches:(function
            | Lex.Resource_exhausted actual -> actual = expected | _ -> false)
          run
      in
      exhausted Lex.Source_bytes (fun () -> ignore (check ~max_bytes:10 source));
      exhausted Lex.Tokens (fun () -> ignore (check ~max_tokens:1 source));
      exhausted Lex.Nesting (fun () -> ignore (check ~max_depth:0 source));
      exhausted Lex.Nesting (fun () ->
          ignore (check ~max_depth:0 (Source.of_string "```agda\nx {- -}")));
      let empty = check ~max_diagnostics:0 (Source.of_string "") in
      require (Lex.has_errors empty) "invalid despite suppressed diagnostic";
      equal_int ~expected:1 (Lex.omitted_diagnostics empty));
  it "should partition and reconstruct arbitrary bytes exactly" (fun () ->
      for byte = 0 to 255 do
        preserves_every_byte (String.make 1 (Char.chr byte))
      done;
      let random = Random.State.make [| 0x616778 |] in
      for _ = 1 to 2000 do
        preserves_every_byte
          (String.init (Random.State.int random 128) (fun _ ->
               Char.chr (Random.State.int random 256)))
      done);
  it "should move forward in every branch at the end of the source" (fun () ->
      (* agda_scan.agda proves Branches.scan-one-progress and scan-one-within: every
         branch of scan_one, lookahead included, moves at least one byte and
         never past the end. Each first byte meets each edge case here. *)
      let tails =
        [
          "";
          "-";
          "!";
          "#";
          "\n";
          "\r";
          "\r\n";
          " ";
          "\t";
          "\x80";
          "\xc3";
          "\xc3\xa9";
          "\xbb\xbf";
          "\xbb";
          "\\";
          "\"";
          "'";
          "x";
        ]
      in
      for byte = 0 to 255 do
        List.iter
          (fun tail ->
            preserves_every_byte (String.make 1 (Char.chr byte) ^ tail))
          tails
      done;
      List.iter preserves_every_byte
        [
          "{-";
          "{!";
          "--";
          "{-#";
          "\"\\";
          "'\\ ";
          "\\x";
          "\xef\xbb";
          "\xef\xbb\xbf";
          "\xef\xbb\xbf\xef\xbb\xbf";
          "{- {- -}";
          "\"a\\  \\b\"";
          "\xe2\x80\xa8";
        ]);
  it "should place every token at the line and column of its first byte"
    (fun () ->
      (* lex.agda proves walk-++, walk-plains, walk-line, tab-stop-next and
         crlf-once: a token's place is the walk over the scalars before it,
         a tab moves to the next column 8k + 1, CRLF ends one line, and the
         bulk paths agree with one scalar at a time. *)
      let pieces =
        [|
          "a";
          "x1";
          " ";
          "-";
          "--";
          "{-";
          "-}";
          "(";
          "\"";
          "\t";
          "\n";
          "\r";
          "\r\n";
          "\xc3\xa9";
          "\xce\xbb";
          "\xe2\x86\x92";
          "\xf0\x9f\x98\x80";
          "\xff";
          "\x80";
        |]
      in
      let width byte =
        if byte = '\xc3' || byte = '\xce' then 2
        else if byte = '\xe2' then 3
        else if byte = '\xf0' then 4
        else 1
      in
      let place text stop =
        let rec walk position line column =
          if position >= stop then (line, column)
          else
            match text.[position] with
            | '\r'
              when position + 1 < String.length text
                   && text.[position + 1] = '\n' ->
                walk (position + 2) (line + 1) 1
            | '\n' | '\r' -> walk (position + 1) (line + 1) 1
            | '\t' ->
                walk (position + 1) line (column + (8 - ((column - 1) land 7)))
            | byte -> walk (position + width byte) line (column + 1)
        in
        walk 0 1 1
      in
      let random = Random.State.make [| 0x706c_6163 |] in
      for _ = 1 to 1500 do
        let text =
          String.concat ""
            (List.init (Random.State.int random 40) (fun _ ->
                 pieces.(Random.State.int random (Array.length pieces))))
        in
        let tokens = scan text in
        for index = 0 to Lex.count tokens - 1 do
          let token = Lex.token tokens index in
          let line, column = place text token.#start in
          equal_int ~expected:line token.#line;
          equal_int ~expected:column token.#column
        done
      done);
  it "should tile every literate source built from random lines" (fun () ->
      (* lex.agda proves Layers.layers-tiles and layers-lossless: prose,
         delimiters, foreign blocks and code regions are consumed in order
         and end at the source length, so the tokens tile the source and
         their spellings reproduce it, whether the layers are well formed
         or rejected. *)
      let random = Random.State.make [| 0x6c61_6764 |] in
      let pick items =
        List.nth items (Random.State.int random (List.length items))
      in
      let noise () =
        String.init (Random.State.int random 12) (fun _ ->
            match Random.State.int random 4 with
            | 0 -> Char.chr (128 + Random.State.int random 128)
            | 1 -> pick [ '{'; '-'; '}'; '"'; '\\'; '`'; '\t'; '\x0c' ]
            | _ -> Char.chr (32 + Random.State.int random 95))
      in
      let line () =
        match Random.State.int random 8 with
        | 0 -> "```agda"
        | 1 -> "```"
        | 2 -> "```haskell"
        | 3 -> "\\begin{code}"
        | 4 -> "\\end{code}"
        | 5 -> "x = y {- c -} -- d"
        | _ -> noise ()
      in
      let source () =
        let lines = List.init (Random.State.int random 10) (fun _ -> line ()) in
        let joined =
          String.concat ""
            (List.map (fun l -> l ^ pick [ "\n"; "\r\n"; "\r" ]) lines)
        in
        (if Random.State.bool random then "\xef\xbb\xbf" else "")
        ^ joined ^ noise ()
      in
      for _ = 1 to 600 do
        let text = source () in
        List.iter
          (fun path ->
            let tokens = Lex.scan_literate ~path (Source.of_string text) in
            let position = ref 0 in
            let spelled = Buffer.create (String.length text) in
            for index = 0 to Lex.count tokens - 1 do
              let token = Lex.token tokens index in
              equal_int ~expected:!position token.#start;
              require (token.#length > 0) "an empty literate token";
              Buffer.add_string spelled (Lex.text tokens index);
              position := !position + token.#length
            done;
            equal_int ~expected:(String.length text) !position;
            equal_string ~expected:text (Buffer.contents spelled);
            equal_string ~expected:text
              (Tree.to_string (Lex.tree (Tree.create_store ~capacity:0) tokens)))
          [ "M.lagda.md"; "M.lagda.tex"; "M.lagda" ]
      done);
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
