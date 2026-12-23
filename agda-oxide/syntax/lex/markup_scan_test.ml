let describe, require, assert_eq = Test.(describe, require, assert_eq)
let equal_string, raises = Test.(equal_string, raises)

(* Markup under [--html-syntax]. *)
let () =
  describe "lex markup" @@ fun it ->
  let scan = Lex_fixture_test.scan in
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
