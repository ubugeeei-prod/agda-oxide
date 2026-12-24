let describe, require, assert_eq, equal_int, equal_string, raises =
  Test.(describe, require, assert_eq, equal_int, equal_string, raises)

let scan, significant = Lex_fixture_test.(scan, significant)

let literate path text =
  let tokens = Lex.scan_literate ~path (Source.of_string text) in
  let store = Tree.create_store ~capacity:0 in
  equal_string ~expected:text (Tree.to_string (Lex.tree store tokens));
  tokens

let () =
  describe "literate sources" @@ fun it ->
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
  it "should keep a document without code as prose" (fun () ->
      List.iter
        (fun (path, text) ->
          let tokens = literate path text in
          require (not (Lex.has_errors tokens)) "unexpected diagnostic";
          equal_int ~expected:0 (Lex.significant_count tokens))
        [
          ("M.lagda", "");
          ("M.lagda.tex", "plain text");
          ("M.lagda.md", "```agda\n-- comment\n```");
          ("M.lagda.md", "```other\nx\n```");
          ("M.lagda.md", "~~~agda\nmodule M where\n~~~");
          ("M.lagda", "\\begin{code}\n-- comment");
          ("M.lagda.tex", "\\begin{code}");
          ("M.lagda.md", "```agda\n-- comment");
          ("M.lagda.md", "```agda");
        ]);
  it "should reject malformed or unsupported layers" (fun () ->
      List.iter
        (fun (path, text) ->
          let tokens = literate path text in
          require
            (List.exists
               (fun (d : Lex.diagnostic) -> d.error = Lex.Invalid_literate)
               (Lex.diagnostics tokens))
            "expected a literate diagnostic")
        [
          ("M.lagda.md", "```agda\nx\n```\n~~~{.quiver}```agda\ny\n```");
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
      let malformed = check ~max_diagnostics:0 (Source.of_string "```other") in
      require (Lex.has_errors malformed) "invalid despite suppressed diagnostic";
      equal_int ~expected:1 (Lex.omitted_diagnostics malformed));
  it "should tile every literate source built from random lines" (fun () ->
      (* literate.agda proves Layers.layers-tiles and layers-lossless: prose,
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
      done)
