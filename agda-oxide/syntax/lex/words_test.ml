let describe, require, assert_eq, equal_int, equal_string =
  Test.(describe, require, assert_eq, equal_int, equal_string)

let scan, significant, preserves_every_byte =
  Lex_fixture_test.(scan, significant, preserves_every_byte)

let () =
  describe "words" @@ fun it ->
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
  it "should identify goal, end, and ASCII quantifier tokens" (fun () ->
      let tokens = scan "? forall" in
      assert_eq ~expected:Lex.Hole (Lex.kind tokens 0);
      assert_eq ~expected:Lex.Forall (Lex.kind tokens 2);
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
        ])
