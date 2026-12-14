let describe, equal_int = Test.(describe, equal_int)
let equal_string, same, raises, fail = Test.(equal_string, same, raises, fail)
let assert_eq, invalid_argument = Test.(assert_eq, invalid_argument)

let () =
  describe "fmt" @@ fun it ->
  let scan text = Lex.scan (Source.of_string text) in
  let fmt text = Fmt.render (scan text) in
  it "should apply idempotent rules that preserve layout" (fun () ->
      List.iter
        (fun (source, expected) ->
          let actual = fmt source in
          equal_string ~expected actual;
          equal_string ~expected:actual (fmt actual))
        [
          ("", "");
          ("  ", "");
          ("x  \n", "x\n");
          ("\tx\t\r\n", "\tx\r\n");
          ("x", "x\n");
          ("x\n \t", "x\n");
          ("x\xc2\xa0  ", "x\xc2\xa0\n");
        ]);
  it "should treat comments, literals, and goals as opaque" (fun () ->
      List.iter
        (fun text -> equal_string ~expected:(text ^ "\n") (fmt text))
        [
          "-- comment  ";
          "{- block  -}";
          "\"literal  \ninside  \"";
          "{! x  \n y !}";
        ]);
  it "should keep checked programs checked" (fun () ->
      let source = "id : {A : Set} → A → A  \nid x = x  " in
      let check text =
        match Check.run (Source.of_string text) with
        | Ok checked -> Check.declarations checked
        | Error diagnostic -> fail diagnostic.message
      in
      equal_int ~expected:(check source) (check (fmt source)));
  it "should reuse clean strings and bound edits" (fun () ->
      let source = "name\n" in
      same source (fmt source);
      raises ~expected:"edit budget exhaustion"
        ~matches:(function Fmt.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Fmt.plan ~max_edits:0 (scan "x ")));
      raises ~expected:"invalid source"
        ~matches:(function Fmt.Invalid_source -> true | _ -> false)
        (fun () -> ignore (fmt "\xff")));
  it "should reject a negative edit limit" (fun () ->
      invalid_argument (fun () -> ignore (Fmt.plan ~max_edits:(-1) (scan "x"))));
  it "should plan one edit per blank run at the exact edit limit" (fun () ->
      let tokens = scan "x \t\n \t\ny " in
      let edits = Fmt.plan ~max_edits:4 tokens in
      raises ~expected:"edit budget exhaustion"
        ~matches:(function Fmt.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Fmt.plan ~max_edits:3 tokens));
      assert_eq
        ~expected:
          [ (1, 1, 2, ""); (3, 4, 2, ""); (6, 8, 1, ""); (7, 9, 0, "\n") ]
        (List.map
           (fun (edit : Fmt.edit) ->
             (edit.token, edit.start, edit.removed, edit.inserted))
           edits))

let () =
  describe "fmt markup" @@ fun it ->
  let scan text = Lex.scan (Source.of_string text) in
  let fmt text = Fmt.render (scan text) in
  let option = "{-# OPTIONS --html-syntax #-}\n" in
  (* The texts JSX reads from every markup text token, in order. *)
  let texts text =
    let tokens = scan text in
    List.filter_map
      (fun index ->
        if Lex.kind tokens index = Lex.Markup_text then
          match Lex.literal tokens index with
          | Ok (Lex.Text text) -> Some text
          | _ -> None
        else None)
      (List.init (Lex.count tokens) Fun.id)
  in
  it "should indent markup by its structure" (fun () ->
      let source =
        option
        ^ "x = do\n\
          \  return html⟦\n\
           <div class=\"a\"\n\
          \        id=\"b\">\n\
          \          <p>Count:   \n\
          \      {f\n\
          \   q}</p>\n\
          \  <>\n\
           <br/>\n\
          \      </>\n\
          \           </div>\n\
          \      ⟧\n"
      in
      let expected =
        option
        ^ "x = do\n\
          \  return html⟦\n\
          \    <div class=\"a\"\n\
          \      id=\"b\">\n\
          \      <p>Count:\n\
          \        {f\n\
          \   q}</p>\n\
          \      <>\n\
          \        <br/>\n\
          \      </>\n\
          \    </div>\n\
          \  ⟧\n"
      in
      let actual = fmt source in
      equal_string ~expected actual;
      equal_string ~expected:actual (fmt actual);
      assert_eq ~expected:(texts source) (texts actual));
  it "should keep text values, splices, and one-line markup" (fun () ->
      List.iter
        (fun source ->
          let source = option ^ source in
          let actual = fmt source in
          assert_eq ~expected:(texts source) (texts actual);
          equal_string ~expected:actual (fmt actual))
        [
          "x = html⟦<p>a  b {c}   d</p>⟧\n";
          "x = html⟦\n<p>\n  one\n\n\n two  \n  three</p>\n⟧\n";
          "x = html⟦\r\n  <p>\r\n a \r\n</p>\r\n⟧\r\n";
          "x = html⟦\n<p>{do\n   a\n   b}</p>\n⟧\n";
          "x = html⟦\n<p>{- c\n -}\n</p>\n⟧\n";
        ];
      equal_string
        ~expected:(option ^ "x = html⟦<p>a  b {c}   d</p>⟧\n")
        (fmt (option ^ "x = html⟦<p>a  b {c}   d</p>⟧\n")));
  it "should leave html⟦ alone without the option" (fun () ->
      let source = "x = html⟦\n<p>\n a</p>\n  ⟧\n" in
      equal_string ~expected:source (fmt source))
