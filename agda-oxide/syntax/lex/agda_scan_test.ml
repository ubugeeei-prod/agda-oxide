let describe, require, assert_eq = Test.(describe, require, assert_eq)
let equal_int = Test.equal_int
let equal_string = Test.equal_string

let () =
  describe "Agda scanning" @@ fun it ->
  let scan, significant, preserves_every_byte =
    Lex_fixture_test.(scan, significant, preserves_every_byte)
  in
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
  (* The position of the token that follows a prefix. Bulk skipping must give
        the same answer as advancing one scalar at a time. *)
  let after prefix =
    let tokens = scan (prefix ^ "x") in
    let last = Lex.token tokens (Lex.count tokens - 1) in
    equal_int ~expected:(String.length prefix) last.#start;
    (last.#line, last.#column)
  in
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
        (significant (scan "x..y ... | z")))
