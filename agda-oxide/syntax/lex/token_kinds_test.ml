let describe, assert_eq = Test.(describe, assert_eq)

let all =
  [
    Lex.Name;
    Lex.Keyword;
    Lex.Decimal;
    Lex.String;
    Lex.Character;
    Lex.Whitespace;
    Lex.Newline;
    Lex.Bom;
    Lex.Line_comment;
    Lex.Block_comment;
    Lex.Pragma;
    Lex.Hole;
    Lex.Underscore;
    Lex.Left_paren;
    Lex.Right_paren;
    Lex.Left_brace;
    Lex.Right_brace;
    Lex.Dot;
    Lex.Semicolon;
    Lex.At;
    Lex.Colon;
    Lex.Equals;
    Lex.Arrow;
    Lex.Lambda;
    Lex.Forall;
    Lex.Bar;
    Lex.Invalid;
    Lex.End;
    Lex.Left_instance;
    Lex.Right_instance;
    Lex.Natural;
    Lex.Negative;
    Lex.Exponent;
    Lex.Markup_open;
    Lex.Markup_close;
    Lex.Markup_text;
    Lex.Tag_open;
    Lex.End_tag_open;
    Lex.Tag_close;
    Lex.Self_close;
  ]

let () =
  describe "token kinds" @@ fun it ->
  it "should give each kind a name of its own" (fun () ->
      let names = List.map Lex.kind_name all in
      assert_eq ~expected:(List.length all)
        (List.length (List.sort_uniq String.compare names)));
  it "should only treat white space and comments as trivia" (fun () ->
      assert_eq
        ~expected:
          [ "whitespace"; "newline"; "bom"; "line_comment"; "block_comment" ]
        (List.map Lex.kind_name (List.filter Lex.is_trivia all)));
  it "should store every kind without changing it" (fun () ->
      let kinds source =
        let tokens = Lex.scan (Source.of_string source) in
        List.init (Lex.count tokens) (fun index ->
            Lex.kind_name (Lex.kind tokens index))
      in
      assert_eq
        ~expected:
          [
            "bom";
            "name";
            "whitespace";
            "colon";
            "whitespace";
            "underscore";
            "newline";
            "line_comment";
          ]
        (kinds "\xef\xbb\xbfx : _\n-- c");
      assert_eq
        ~expected:
          [
            "left_paren";
            "lambda";
            "whitespace";
            "decimal";
            "whitespace";
            "arrow";
            "whitespace";
            "string";
            "right_paren";
            "block_comment";
          ]
        (kinds "(λ 1 → \"s\"){- c -}"))
