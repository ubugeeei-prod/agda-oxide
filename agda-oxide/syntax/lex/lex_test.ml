let describe, require, assert_eq = Test.(describe, require, assert_eq)
let equal_int = Test.equal_int
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, failf = Test.(invalid_argument, failf)

let () =
  describe "lex" @@ fun it ->
  let scan text = Lex.scan (Source.of_string text) in
  it "should require decimal digits on both sides of an exponent marker"
    (fun () ->
      List.iter
        (fun s ->
          let tokens = scan s in
          assert_eq ~expected:Lex.Exponent (Lex.kind tokens 0);
          equal_string ~expected:s (Lex.text tokens 0);
          equal_int ~expected:(-1) (Lex.natural tokens 0))
        [ "50e3"; "-1E3"; "0e+12"; "001E-20"; "-09e+0"; "9E09"; "0e-0" ];
      List.iter
        (fun s ->
          let tokens = scan s in
          assert_eq ~expected:Lex.Name (Lex.kind tokens 0);
          equal_string ~expected:s (Lex.text tokens 0))
        [
          "e3"; "1e"; "1e-"; "1E+"; "1E++1"; "3e12m"; "+5e3"; "0x1e-2"; "0b10e3";
        ]);
  it "should keep the sign, point and exponent in a lossless fraction"
    (fun () ->
      let tokens = scan "(-9.0E-9)" in
      equal_int ~expected:5 (Lex.count tokens);
      assert_eq ~expected:Lex.Left_paren (Lex.kind tokens 0);
      assert_eq ~expected:Lex.Negative (Lex.kind tokens 1);
      equal_int ~expected:9 (Lex.natural tokens 1);
      equal_string ~expected:"-9" (Lex.text tokens 1);
      assert_eq ~expected:Lex.Dot (Lex.kind tokens 2);
      assert_eq ~expected:Lex.Exponent (Lex.kind tokens 3);
      equal_string ~expected:"0E-9" (Lex.text tokens 3);
      equal_int ~expected:(-1) (Lex.natural tokens 3);
      assert_eq ~expected:Lex.Right_paren (Lex.kind tokens 4));
  let significant tokens =
    List.init (Lex.count tokens) Fun.id
    |> List.filter (fun index ->
           not (Lex.is_trivia (Lex.token tokens index).#kind))
    |> List.map (fun index -> Lex.text tokens index)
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
  let preserves_every_byte text =
    let tokens = scan text in
    let position = ref 0 in
    let significant = ref 0 in
    for index = 0 to Lex.count tokens - 1 do
      let token = Lex.token tokens index in
      equal_int ~expected:!position token.#start;
      require (token.#length > 0) "a concrete token made no progress";
      if not (Lex.is_trivia token.#kind) then incr significant;
      assert_eq ~expected:token.#kind (Lex.kind tokens index);
      equal_int ~expected:token.#line (Lex.line tokens index);
      equal_int ~expected:token.#column (Lex.column tokens index);
      require
        (Lex.matches tokens index (Lex.text tokens index))
        "spelling changed";
      require (not (Lex.matches tokens index "")) "an empty concrete token";
      position := !position + token.#length
    done;
    equal_int ~expected:!significant (Lex.significant_count tokens);
    equal_int ~expected:(String.length text) !position;
    let eof = Lex.count tokens in
    let end_ = Lex.token tokens eof in
    assert_eq ~expected:Lex.End (Lex.kind tokens eof);
    equal_int ~expected:end_.#line (Lex.line tokens eof);
    equal_int ~expected:end_.#column (Lex.column tokens eof);
    require (Lex.matches tokens eof "") "EOF should match the empty spelling";
    require (not (Lex.matches tokens eof "x")) "EOF matched a nonempty spelling";
    let store = Tree.create_store ~capacity:0 in
    equal_string ~expected:text (Tree.to_string (Lex.tree store tokens))
  in
  (* The position of the token that follows a prefix. Bulk skipping must give
        the same answer as advancing one scalar at a time. *)
  let after prefix =
    let tokens = scan (prefix ^ "x") in
    let last = Lex.token tokens (Lex.count tokens - 1) in
    equal_int ~expected:(String.length prefix) last.#start;
    (last.#line, last.#column)
  in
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
      (* lex.agda proves Branches.scan-one-progress and scan-one-within: every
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
  it "should read maximal names and keywords only at boundaries" (fun () ->
      let tokens =
        scan
          "module M where\n\
           x=y : Set\n\
           f→g = λx → x\n\
           _+_ data? :: 0b foo__bar _→_"
      in
      assert_eq
        ~expected:
          [
            "module";
            "M";
            "where";
            "x=y";
            ":";
            "Set";
            "f→g";
            "=";
            "λx";
            "→";
            "x";
            "_+_";
            "data?";
            "::";
            "0b";
            "foo__bar";
            "_→_";
          ]
        (significant tokens);
      equal_int ~expected:2 (List.length (Lex.diagnostics tokens)));
  it "should read a backslash before a letter as a lambda" (fun () ->
      (* Agda's [@start]: a name cannot begin with a backslash and a letter,
         an underscore, or a non-ASCII letter; before another name character
         the backslash begins a name, and inside a name it is a character. *)
      let tokens = scan "\\x \\_ \\α \\{ \\ f\\g \\1 \\→ \\\\x" in
      assert_eq
        ~expected:
          [
            "\\";
            "x";
            "\\";
            "_";
            "\\";
            "α";
            "\\";
            "{";
            "\\";
            "f\\g";
            "\\1";
            "\\→";
            "\\\\x";
          ]
        (significant tokens);
      let kinds =
        List.init (Lex.count tokens) Fun.id
        |> List.filter (fun index -> Lex.kind tokens index = Lex.Lambda)
      in
      equal_int ~expected:5 (List.length kinds);
      (* At the end of the input it is a lambda as well. *)
      assert_eq ~expected:Lex.Lambda (Lex.kind (scan "\\") 0));
  it "should read natural magnitudes without changing their spellings"
    (fun () ->
      List.iter
        (fun (spelling, expected) ->
          let tokens = scan spelling in
          equal_int ~expected:1 (Lex.significant_count tokens);
          equal_int ~expected (Lex.natural tokens 0);
          equal_string ~expected:spelling (Lex.text tokens 0))
        [
          ("000", 0);
          ("1_024", 1024);
          ("0b11_01", 13);
          ("0xDE_AD", 57005);
          ("0xE9", 233);
          ("0x1e2", 482);
          (Int.to_string max_int, max_int);
          (Printf.sprintf "0x%x" max_int, max_int);
          ("0b" ^ String.make (Sys.int_size - 1) '1', max_int);
          (Int64.to_string (Int64.succ (Int64.of_int max_int)), -1);
          (Int.to_string max_int ^ "0", -1);
          ("0x" ^ String.make 32 'f', -1);
          ("0b1" ^ String.make (Sys.int_size - 1) '0', -1);
        ]);
  it "should reject numerals in mixfix name parts" (fun () ->
      List.iter
        (fun spelling ->
          let tokens = scan spelling in
          assert_eq ~expected:Lex.Invalid (Lex.kind tokens 0);
          equal_string ~expected:spelling (Lex.text tokens 0))
        [
          "f_12";
          "_0xAB_";
          "0b1_g";
          "1__2";
          "f_09e+0";
          "1e+2_3";
          "1_2_e3";
          "1_0_";
          "1_A";
        ]);
  it "should leave malformed radix words available as names" (fun () ->
      List.iter
        (fun spelling ->
          let tokens = scan spelling in
          assert_eq ~expected:Lex.Name (Lex.kind tokens 0))
        [ "10th"; "0b102"; "0x"; "f_0xAg"; "0x:"; "0xG"; "1x2"; "0a1" ]);
  it "should classify a single scalar up to a malformed byte" (fun () ->
      List.iter
        (fun (word, kind) ->
          let tokens = scan (word ^ "\xff" ^ word ^ "'") in
          equal_int ~expected:3 (Lex.count tokens);
          assert_eq ~expected:kind (Lex.kind tokens 0);
          equal_string ~expected:word (Lex.text tokens 0);
          assert_eq ~expected:Lex.Invalid (Lex.kind tokens 1);
          equal_int ~expected:2 (Lex.column tokens 1);
          assert_eq
            ~expected:
              [
                {
                  Lex.error = Lex.Invalid_utf8;
                  start = String.length word;
                  length = 1;
                };
              ]
            (Lex.diagnostics tokens);
          assert_eq ~expected:Lex.Name (Lex.kind tokens 2);
          equal_string ~expected:(word ^ "'") (Lex.text tokens 2);
          equal_int ~expected:5 (Lex.column tokens 3))
        [
          ("x", Lex.Name);
          ("0", Lex.Decimal);
          ("9", Lex.Decimal);
          ("_", Lex.Underscore);
          ("\\", Lex.Lambda);
          ("λ", Lex.Lambda);
          ("μ", Lex.Name);
          ("→", Lex.Arrow);
          ("↛", Lex.Name);
          ("∀", Lex.Forall);
          ("⦃", Lex.Left_instance);
          ("⦄", Lex.Right_instance);
          ("𝐀", Lex.Name);
        ]);
  it "should recognize Unicode instance braces only as whole words" (fun () ->
      let text = "⦃ x ⦄ ⦃x x⦄" in
      preserves_every_byte text;
      let tokens = scan text in
      let token index expected kind =
        assert_eq ~expected:kind (Lex.kind tokens index);
        equal_string ~expected (Lex.text tokens index)
      in
      token 0 "⦃" Lex.Left_instance;
      token 4 "⦄" Lex.Right_instance;
      token 6 "⦃x" Lex.Name;
      token 8 "x⦄" Lex.Name;
      equal_int ~expected:3 (Lex.token tokens 0).#length;
      equal_int ~expected:5 (Lex.column tokens 4));
  it "should mix ASCII and longer scalars in names and spaces" (fun () ->
      let tokens = scan "aλb  \t\xc2\xa0 ∀x'" in
      assert_eq
        ~expected:
          [ ("name", 0, 4, 1); ("whitespace", 4, 6, 4); ("name", 10, 5, 11) ]
        (List.init (Lex.count tokens) (fun index ->
             let token = Lex.token tokens index in
             ( Lex.kind_name token.#kind,
               token.#start,
               token.#length,
               token.#column )));
      (* A no-break space ends a name; an invalid byte ends it and is kept. *)
      assert_eq ~expected:[ "a"; "b" ] (significant (scan "a\xc2\xa0b"));
      let broken = scan "ab\xffcd" in
      equal_int ~expected:3 (Lex.count broken);
      assert_eq ~expected:Lex.Invalid (Lex.token broken 1).#kind;
      require (Lex.has_errors broken) "the error state");
  it "should keep comments, pragmas, and holes in distinct roles" (fun () ->
      let text =
        "{-# OPTIONS --safe #-}\n{- a {- b -} c -} x -- λ\n{! f {!x!} !}"
      in
      let tokens = scan text in
      require (not (Lex.has_errors tokens)) "well-formed nesting was rejected";
      assert_eq
        ~expected:[ "{-# OPTIONS --safe #-}"; "x"; "{! f {!x!} !}" ]
        (significant tokens);
      preserves_every_byte text);
  it "should not start comments inside quoted text" (fun () ->
      let tokens = scan "\"{- not a comment -} \\\"\" '\\n' 'λ'" in
      require (not (Lex.has_errors tokens)) "escaped quote did not close";
      assert_eq
        ~expected:[ "\"{- not a comment -} \\\"\""; "'\\n'"; "'λ'" ]
        (significant tokens));
  it "should begin a comment with two dashes only at the start of a token"
    (fun () ->
      (* Whatever follows them, as upstream reads it: [-->] and [--x] are
            comments, and [x--y] is one name. *)
      assert_eq ~expected:[ "a"; "c" ] (significant (scan "a --> b\nc"));
      assert_eq ~expected:[ "a"; "c" ] (significant (scan "a --x\nc"));
      assert_eq ~expected:[ "a"; "c" ] (significant (scan "a ---- b\nc"));
      assert_eq ~expected:[ "x--y"; "z" ] (significant (scan "x--y z"));
      assert_eq ~expected:[ "x--"; "z" ] (significant (scan "x-- z"));
      assert_eq ~expected:[ "a"; "b" ] (significant (scan "a {--} b")));
  it "should place positions after a BOM, CRLF, tabs, and Unicode" (fun () ->
      let tokens = scan "\xef\xbb\xbfλ\r\n\tx\n" in
      let x = Lex.token tokens 4 in
      equal_string ~expected:"x" (Lex.text tokens 4);
      equal_int ~expected:2 x.#line;
      equal_int ~expected:9 x.#column;
      let eof = Lex.token tokens (Lex.count tokens) in
      equal_int ~expected:3 eof.#line;
      equal_int ~expected:1 eof.#column;
      equal_int ~expected:0 eof.#length);
  it "should count scalars, tabs, and lines in positions after comments"
    (fun () ->
      assert_eq ~expected:(1, 10) (after "{- abc -}");
      (* A scalar of several bytes is one column. *)
      assert_eq ~expected:(1, 10) (after "{- λ→∀ -}");
      (* A tab moves to the next multiple of eight, also inside a comment. *)
      assert_eq ~expected:(1, 11) (after "{-\t-}");
      assert_eq ~expected:(1, 19) (after "{- a\tb\t-}");
      assert_eq ~expected:(2, 6) (after "{- a\nbc -}");
      assert_eq ~expected:(2, 6) (after "{- a\r\nbc -}");
      assert_eq ~expected:(2, 6) (after "{- a\rbc -}");
      (* Bytes that only begin a delimiter are ordinary. *)
      assert_eq ~expected:(1, 14) (after "{- a-b{c}d -}");
      assert_eq ~expected:(1, 16) (after "{- {- - -} } -}");
      assert_eq ~expected:(1, 10) (after "{! a!b !}");
      assert_eq ~expected:(2, 1) (after "-- λ\tz\n");
      (* A comment that ends the input leaves the end where its last scalar is. *)
      let tokens = scan "-- aλ\tb" in
      let end_ = Lex.token tokens (Lex.count tokens) in
      equal_int ~expected:1 end_.#line;
      equal_int ~expected:10 end_.#column);
  it "should preserve comment positions at every word lane" (fun () ->
      for lane = 0 to 7 do
        let before = String.make (16 + lane) 'a' in
        let tail = String.make 17 'b' ^ "-}" in
        let column = 3 + String.length before in
        for byte = 0 to 127 do
          let comment = "{-" ^ before ^ String.make 1 (Char.chr byte) ^ tail in
          let line, column =
            match byte with
            | 10 | 13 -> (2, 1)
            | 9 -> (1, column + (8 - ((column - 1) land 7)))
            | _ -> (1, column + 1)
          in
          assert_eq
            ~expected:(line, column + String.length tail)
            (after comment)
        done;
        let nested = "{-" ^ before ^ "{-nested-}" ^ tail in
        let tokens = scan (nested ^ "x") in
        equal_int ~expected:2 (Lex.count tokens);
        require (not (Lex.has_errors tokens)) "the nested delimiters were lost";
        let bad = scan ("{-" ^ before ^ "\xff" ^ tail ^ "x") in
        require (Lex.has_errors bad) "malformed UTF-8 in a comment was skipped"
      done);
  it "should retain and diagnose malformed input" (fun () ->
      List.iter
        (fun text ->
          let tokens = scan text in
          require (Lex.has_errors tokens) "malformed input had no error";
          preserves_every_byte text)
        [
          "\xff";
          "-- \xff";
          "{- \xc0\x80 -}";
          "\000";
          "{-";
          "{!";
          "\"";
          "'";
          "foo__bar";
        ];
      let tokens = Lex.scan ~max_diagnostics:0 (Source.of_string "\xff\xfe") in
      require (Lex.has_errors tokens) "a zero diagnostic budget hid failure";
      equal_int ~expected:0 (List.length (Lex.diagnostics tokens));
      equal_int ~expected:2 (Lex.omitted_diagnostics tokens));
  it "should report each exhausted resource distinctly" (fun () ->
      let exhausted expected exercise =
        raises ~expected:"lex resource exhaustion"
          ~matches:(function
            | Lex.Resource_exhausted actual -> actual = expected | _ -> false)
          exercise
      in
      exhausted Lex.Source_bytes (fun () ->
          ignore (Lex.scan ~max_bytes:0 (Source.of_string "x")));
      exhausted Lex.Tokens (fun () ->
          ignore (Lex.scan ~max_tokens:0 (Source.of_string "x")));
      exhausted Lex.Nesting (fun () ->
          ignore (Lex.scan ~max_depth:1 (Source.of_string "{- {- -} -}")));
      List.iter
        (fun index ->
          invalid_argument (fun () ->
              let _ = Lex.token (scan "x") index in
              ());
          invalid_argument (fun () -> ignore (Lex.kind (scan "x") index));
          invalid_argument (fun () -> ignore (Lex.line (scan "x") index));
          invalid_argument (fun () -> ignore (Lex.column (scan "x") index));
          invalid_argument (fun () -> ignore (Lex.matches (scan "x") index "")))
        [ -1; 2; max_int ];
      invalid_argument (fun () ->
          ignore (Lex.scan ~max_tokens:(-1) (Source.of_string ""))));
  it "should visit only significant tokens and mark their first line entries"
    (fun () ->
      let tokens =
        scan
          "\xef\xbb\xbf  a {- block -} b -- tail\r\n{-\n-}\t\xff c\n\n{! !}\n"
      in
      let visits = ref [] in
      Lex.iter_significant tokens (fun ~position ~index ~begins_line ->
          visits := (position, Lex.text tokens index, begins_line) :: !visits);
      assert_eq
        ~expected:
          [
            (0, "a", true);
            (1, "b", false);
            (2, "\xff", true);
            (3, "c", false);
            (4, "{! !}", true);
          ]
        (List.rev !visits));
  it "should count and visit every trivia mask and tail at the token limit"
    (fun () ->
      (* Each newline and parenthesis is one token. The first eight bytes
         cover all flag patterns, then each prefix repeats as a short tail. *)
      for mask = 0 to 255 do
        for length = 0 to 15 do
          let expected = ref 0 in
          let text =
            String.init length (fun i ->
                if mask land (1 lsl (i land 7)) <> 0 then '\n'
                else (
                  incr expected;
                  '('))
          in
          let tokens = Lex.scan ~max_tokens:length (Source.of_string text) in
          equal_int ~expected:length (Lex.count tokens);
          equal_int ~expected:!expected (Lex.significant_count tokens);
          let visited = ref 0 in
          let previous = ref (-1) in
          Lex.iter_significant tokens (fun ~position ~index ~begins_line ->
              equal_int ~expected:!visited position;
              require (index > !previous) "significant tokens out of order";
              assert_eq ~expected:'(' text.[index];
              assert_eq
                ~expected:(index = 0 || text.[index - 1] = '\n')
                begins_line;
              previous := index;
              incr visited);
          equal_int ~expected:!expected !visited
        done
      done);
  it "should visit significant tokens without per-token allocation" (fun () ->
      let tokens = scan (String.make 4096 '(') in
      let visited = ref 0 in
      let before = Gc.allocated_bytes () in
      Lex.iter_significant tokens (fun ~position:_ ~index:_ ~begins_line:_ ->
          incr visited);
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected:4096 !visited;
      if allocated > 256. then
        failf "visiting significant tokens allocated %.0f bytes" allocated);
  it "should bound token storage by the input bytes and configured budget"
    (fun () ->
      List.iter
        (fun length ->
          let source = Source.of_string (String.make length '(') in
          let tokens = Lex.scan ~max_tokens:length source in
          equal_int ~expected:length (Lex.count tokens);
          equal_int ~expected:length (Lex.significant_count tokens);
          let eof = Lex.token tokens length in
          equal_int ~expected:length eof.#start;
          if length > 0 then
            raises ~expected:"token budget exhausted"
              ~matches:(function
                | Lex.Resource_exhausted Lex.Tokens -> true | _ -> false)
              (fun () -> ignore (Lex.scan ~max_tokens:(length - 1) source)))
        [ 0; 1; 63; 64; 65; 127; 128; 129 ];
      let source = Source.of_string "x" in
      let before = Gc.allocated_bytes () in
      let tokens = Lex.scan source in
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected:1 (Lex.count tokens);
      if allocated > 512. then
        failf "a one-byte source allocated %.0f bytes" allocated);
  it "should close the last range when the token buffer is full" (fun () ->
      List.iter
        (fun count ->
          let prefix = String.make (count - 1) '(' in
          List.iter
            (fun last ->
              let text = prefix ^ last in
              let tokens = Lex.scan ~max_tokens:count (Source.of_string text) in
              equal_int ~expected:count (Lex.count tokens);
              let index = count - 1 in
              let token = Lex.token tokens index in
              equal_int ~expected:index token.#start;
              equal_int ~expected:(String.length last) token.#length;
              equal_string ~expected:last (Lex.text tokens index);
              require (Lex.matches tokens index last) "last spelling changed";
              equal_int ~expected:(String.length text)
                (Lex.token tokens count).#start)
            [ "\xff"; "λx"; "\r\n"; "{- unterminated"; "a_long_last_name" ])
        [ 1; 2; 63; 64; 65; 127; 128; 129 ]);
  it "should keep dense token storage within the packed buffer budget"
    (fun () ->
      let count = 4096 in
      let source = Source.of_string (String.make count '(') in
      Gc.full_major ();
      let before = Gc.allocated_bytes () in
      let tokens = Lex.scan source in
      let allocated = Gc.allocated_bytes () -. before in
      equal_int ~expected:count (Lex.count tokens);
      (* Doubling uses fewer than twice the final slots. Allow a byte per
         slot beyond the 13-byte payload for headers and the final boundary. *)
      if allocated > float_of_int (2 * count * 14) then
        failf "dense tokens allocated %.0f bytes" allocated);
  it "should not allocate per byte in long runs" (fun () ->
      List.iter
        (fun bytes ->
          let source = Source.of_string bytes in
          Gc.full_major ();
          let before = Gc.allocated_bytes () in
          let tokens = Lex.scan source in
          let allocated = Gc.allocated_bytes () -. before in
          equal_int ~expected:1 (Lex.count tokens);
          if allocated > 4096. then
            failf "one long token allocated %.0f bytes" allocated)
        [
          String.make (1024 * 1024) 'x';
          String.make (1024 * 1024) '_';
          String.init (1024 * 1024) (fun i -> "λ".[i land 1]);
        ]);
  it "should keep every token as storage grows" (fun () ->
      (* Far more tokens than the first block holds, of varying kinds and widths. *)
      let count = 5000 in
      let text =
        String.concat ""
          (List.init count (fun index ->
               if index mod 3 = 0 then "(\n" else Printf.sprintf "x%d " index))
      in
      let tokens = scan text in
      let position = ref 0 and line = ref 1 and column = ref 1 in
      for index = 0 to Lex.count tokens - 1 do
        let token = Lex.token tokens index in
        equal_int ~expected:!position token.#start;
        equal_int ~expected:!line token.#line;
        equal_int ~expected:!column token.#column;
        position := !position + token.#length;
        if token.#kind = Lex.Newline then (
          incr line;
          column := 1)
        else column := !column + token.#length
      done;
      equal_int ~expected:(String.length text) !position;
      equal_int ~expected:(2 * count) (Lex.count tokens);
      assert_eq ~expected:Lex.Left_paren (Lex.token tokens 0).#kind;
      assert_eq
        ~expected:(Printf.sprintf "x%d" (count - 1))
        (Lex.text tokens (Lex.count tokens - 2)));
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
        ]);
  it "should refuse invalid lexer budgets before examining source" (fun () ->
      let source = Source.of_string "" in
      List.iter invalid_argument
        [
          (fun () -> ignore (Lex.scan ~max_tokens:(-1) source));
          (fun () -> ignore (Lex.scan ~max_depth:(-1) source));
        ];
      raises ~expected:"nesting budget"
        ~matches:(function
          | Lex.Resource_exhausted Nesting -> true | _ -> false)
        (fun () -> ignore (Lex.scan ~max_depth:0 (Source.of_string "{- -}"))));
  it "should identify goal, end, and ASCII quantifier tokens" (fun () ->
      let tokens = scan "? forall" in
      Test.assert_eq ~expected:Lex.Hole (Lex.kind tokens 0);
      Test.assert_eq ~expected:Lex.Forall (Lex.kind tokens 2);
      equal_string ~expected:"hole" (Lex.kind_name (Lex.kind tokens 0));
      equal_string ~expected:"end"
        (Lex.kind_name (Lex.kind tokens (Lex.count tokens))));
  it "should classify every reserved word and leave primed spellings as names"
    (fun () ->
      List.iter
        (fun word ->
          let tokens = scan word in
          require
            (Lex.count tokens = 1 && Lex.kind tokens 0 <> Lex.Name)
            (Printf.sprintf "%S was not reserved: %d tokens, %s" word
               (Lex.count tokens)
               (Lex.kind_name (Lex.kind tokens 0)));
          let primed = scan (word ^ "'") in
          require
            (Lex.count primed = 1 && Lex.kind primed 0 = Lex.Name)
            (Printf.sprintf "%S' was not a name" word))
        [
          "=";
          "|";
          ":";
          "?";
          "\\";
          "->";
          "λ";
          "do";
          "in";
          "→";
          "∀";
          "let";
          "data";
          "open";
          "with";
          "field";
          "infix";
          "macro";
          "quote";
          "using";
          "where";
          "forall";
          "hiding";
          "import";
          "infixl";
          "infixr";
          "module";
          "mutual";
          "opaque";
          "public";
          "record";
          "syntax";
          "tactic";
          "overlap";
          "pattern";
          "private";
          "rewrite";
          "unquote";
          "abstract";
          "instance";
          "renaming";
          "variable";
          "inductive";
          "postulate";
          "primitive";
          "quoteTerm";
          "unfolding";
          "unquoteDef";
          "coinductive";
          "constructor";
          "interleaved";
          "unquoteDecl";
          "eta-equality";
          "no-eta-equality";
        ];
      List.iter
        (fun word ->
          let tokens = scan word in
          require
            (Lex.count tokens = 1 && Lex.kind tokens 0 = Lex.Name)
            (Printf.sprintf "%S was reserved" word))
        [
          "dot";
          "lets";
          "datas";
          "fields";
          "modules";
          "abstracts";
          "eta-equalit";
        ]);
  it "should scan dot runs as single dots despite the reserved dot words"
    (fun () ->
      let kinds text =
        let tokens = scan text in
        List.init (Lex.count tokens) (Lex.kind tokens)
      in
      Test.assert_eq ~expected:[ Lex.Dot; Lex.Dot ] (kinds "..");
      Test.assert_eq ~expected:[ Lex.Dot; Lex.Dot; Lex.Dot ] (kinds "...");
      Test.assert_eq
        ~expected:[ "x"; "."; "."; "y"; "."; "."; "."; "|"; "z" ]
        (significant (scan "x..y ... | z")));
  it "should refuse negative byte and diagnostic budgets" (fun () ->
      let source = Source.of_string "" in
      invalid_argument (fun () -> ignore (Lex.scan ~max_bytes:(-1) source));
      invalid_argument (fun () ->
          ignore (Lex.scan ~max_diagnostics:(-1) source)))

(* Markup under [--html-syntax]. *)
let () =
  describe "lex markup" @@ fun it ->
  let scan text = Lex.scan (Source.of_string text) in
  let option = "{-# OPTIONS --safe --html-syntax #-}\n" in
  let all tokens =
    List.init (Lex.count tokens) (fun index ->
        (Lex.kind tokens index, Lex.text tokens index))
  in
  let markup tokens =
    List.filter (fun (kind, _) -> not (Lex.is_trivia kind)) (all tokens)
  in
  let lossless text =
    let tokens = scan text in
    equal_string ~expected:text (String.concat "" (List.map snd (all tokens)));
    tokens
  in
  let body text =
    let tokens = lossless (option ^ text) in
    require (Lex.markup tokens) "the option enables markup";
    List.tl (markup tokens)
  in
  it "should keep html⟦ an ordinary name without the option" (fun () ->
      let tokens = lossless "x = html⟦ <p>a</p> ⟧" in
      require (not (Lex.markup tokens)) "markup stays off";
      assert_eq
        ~expected:
          [
            (Lex.Name, "x");
            (Lex.Equals, "=");
            (Lex.Name, "html⟦");
            (Lex.Name, "<p>a</p>");
            (Lex.Name, "⟧");
          ]
        (markup tokens));
  it "should scan tags, attributes, text, and splices with the option"
    (fun () ->
      assert_eq
        ~expected:
          [
            (Lex.Name, "x");
            (Lex.Equals, "=");
            (Lex.Markup_open, "html⟦");
            (Lex.Markup_text, " ");
            (Lex.Tag_open, "<");
            (Lex.Name, "div");
            (Lex.Name, "class");
            (Lex.Equals, "=");
            (Lex.String, "\"c\"");
            (Lex.Name, "onClick");
            (Lex.Equals, "=");
            (Lex.Left_brace, "{");
            (Lex.Name, "f");
            (Lex.Name, "x");
            (Lex.Right_brace, "}");
            (Lex.Tag_close, ">");
            (Lex.Markup_text, "Count: ");
            (Lex.Left_brace, "{");
            (Lex.Name, "show");
            (Lex.Left_brace, "{");
            (Lex.Name, "A");
            (Lex.Right_brace, "}");
            (Lex.Name, "n");
            (Lex.Right_brace, "}");
            (Lex.Tag_open, "<");
            (Lex.Name, "br");
            (Lex.Self_close, "/>");
            (Lex.End_tag_open, "</");
            (Lex.Name, "div");
            (Lex.Tag_close, ">");
            (Lex.Markup_text, "\n");
            (Lex.Markup_close, "⟧");
          ]
        (body
           "x = html⟦ <div class=\"c\" onClick={f x}>Count: {show {A} \
            n}<br/></div>\n\
            ⟧"));
  it "should read an element at the start of a splice as markup" (fun () ->
      assert_eq
        ~expected:
          [
            Lex.Markup_open;
            Lex.Tag_open;
            Lex.Name;
            Lex.Name;
            Lex.Equals;
            Lex.Left_brace;
            Lex.Tag_open;
            Lex.Name;
            Lex.Tag_close;
            Lex.Markup_text;
            Lex.End_tag_open;
            Lex.Name;
            Lex.Tag_close;
            Lex.Right_brace;
            Lex.Self_close;
            Lex.Left_brace;
            Lex.Name;
            Lex.Name;
            Lex.Name;
            Lex.Right_brace;
            Lex.Markup_close;
          ]
        (List.map fst (body "html⟦<S f={ <p>Loading…</p> }/>{x <$> y}⟧")));
  it "should nest markup inside a splice" (fun () ->
      assert_eq
        ~expected:
          [
            Lex.Markup_open;
            Lex.Left_brace;
            Lex.Name;
            Lex.Markup_open;
            Lex.Tag_open;
            Lex.Name;
            Lex.Self_close;
            Lex.Markup_close;
            Lex.Right_brace;
            Lex.Markup_close;
          ]
        (List.map fst (body "html⟦{f html⟦<b/>⟧}⟧")));
  it "should keep comments in markup as trivia and line comments as text"
    (fun () ->
      let tokens = lossless (option ^ "html⟦<p {- c -}>a -- b{- d -}</p>⟧") in
      assert_eq
        ~expected:
          [
            (Lex.Block_comment, "{- c -}");
            (Lex.Markup_text, "a -- b");
            (Lex.Block_comment, "{- d -}");
          ]
        (List.filter
           (fun (kind, _) -> kind = Lex.Block_comment || kind = Lex.Markup_text)
           (all tokens)));
  it "should read text between tags as JSX does" (fun () ->
      let text source =
        let tokens = scan (option ^ "html⟦" ^ source ^ "⟧") in
        let index =
          List.find
            (fun index -> Lex.kind tokens index = Lex.Markup_text)
            (List.init (Lex.count tokens) Fun.id)
        in
        match Lex.literal tokens index with
        | Ok (Lex.Text text) -> text
        | _ -> failf "no text in %S" source
      in
      equal_string ~expected:"Count: " (text "Count: ");
      equal_string ~expected:" a  b " (text " a  b ");
      equal_string ~expected:"" (text "\n   \n  ");
      equal_string ~expected:"one two" (text "\n  one\n\n   two  \n");
      equal_string ~expected:"  a b" (text "  a  \r\n  b"));
  it "should decode character references in text before trimming" (fun () ->
      let text source =
        let tokens = scan (option ^ "html⟦<p>" ^ source ^ "</p>⟧") in
        let index =
          List.find
            (fun index -> Lex.kind tokens index = Lex.Markup_text)
            (List.init (Lex.count tokens) Fun.id)
        in
        match Lex.literal tokens index with
        | Ok (Lex.Text text) -> text
        | _ -> failf "no text in %S" source
      in
      equal_string ~expected:"a & b < c > \"d\" 'e'"
        (text "a &amp; b &lt; c &gt; &quot;d&quot; &apos;e&apos;");
      equal_string ~expected:"\xc2\xa0x\xc2\xa0" (text "&nbsp;x&nbsp;");
      equal_string ~expected:"AB\xe2\x9f\xa6" (text "&#65;&#x42;&#x27e6;");
      equal_string ~expected:"&bogus; & &#xZZ; &#0;"
        (text "&bogus; & &#xZZ; &#0;"));
  it "should read a fragment at the start of a splice as markup" (fun () ->
      assert_eq
        ~expected:
          [
            Lex.Markup_open;
            Lex.Left_brace;
            Lex.Tag_open;
            Lex.Tag_close;
            Lex.Markup_text;
            Lex.End_tag_open;
            Lex.Tag_close;
            Lex.Right_brace;
            Lex.Markup_close;
          ]
        (List.map fst (body "html⟦{<>a</>}⟧")));
  it "should enable markup only from a leading OPTIONS pragma" (fun () ->
      let enabled text = Lex.markup (scan text) in
      require (enabled "-- c\n{-# OPTIONS --html-syntax #-}") "after a comment";
      require
        (enabled "{-# OPTIONS --safe #-}\n{-# OPTIONS --html-syntax #-}")
        "in a later leading pragma";
      require
        (not (enabled "module M where\n{-# OPTIONS --html-syntax #-}"))
        "after a declaration";
      require
        (not (enabled "{-# OPTIONS --html-syntaxes #-}"))
        "a different option";
      require
        (not (enabled "{-# BUILTIN --html-syntax #-}"))
        "a different pragma");
  it "should report an unclosed block, splice, or tag byte at its start"
    (fun () ->
      let diagnostics text =
        List.map
          (fun (d : Lex.diagnostic) ->
            (d.error, d.start - String.length option))
          (Lex.diagnostics (lossless (option ^ text)))
      in
      assert_eq
        ~expected:[ (Lex.Unterminated_markup, 2) ]
        (diagnostics "x html⟦ <p>a</p>");
      assert_eq
        ~expected:[ (Lex.Unterminated_splice, 11) ]
        (diagnostics "html⟦ <p>{x </p> ⟧");
      assert_eq
        ~expected:[ (Lex.Invalid_markup, 11) ]
        (diagnostics "html⟦ <p '>a</p>⟧"));
  it "should bound markup nesting" (fun () ->
      let source = Source.of_string (option ^ "html⟦{html⟦{html⟦⟧}⟧}⟧") in
      ignore (Lex.scan ~max_depth:6 source);
      raises ~expected:"Resource_exhausted Nesting"
        ~matches:(function
          | Lex.Resource_exhausted Lex.Nesting -> true | _ -> false)
        (fun () -> ignore (Lex.scan ~max_depth:4 source)))
