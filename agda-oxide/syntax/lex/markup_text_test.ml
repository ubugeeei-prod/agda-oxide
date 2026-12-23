let describe, equal_string, failf = Test.(describe, equal_string, failf)
let scan = Lex_fixture_test.scan

(* The value of the first text between the brackets of [html⟦ … ⟧]. *)
let text source =
  let option = "{-# OPTIONS --safe --html-syntax #-}\n" in
  let tokens = scan (option ^ "html⟦" ^ source ^ "⟧") in
  let index =
    List.find
      (fun index -> Lex.kind tokens index = Lex.Markup_text)
      (List.init (Lex.count tokens) Fun.id)
  in
  match Lex.literal tokens index with
  | Ok (Lex.Text text) -> text
  | _ -> failf "no text in %S" source

let () =
  describe "markup text" @@ fun it ->
  it "should read text between tags as JSX does" (fun () ->
      equal_string ~expected:"Count: " (text "Count: ");
      equal_string ~expected:" a  b " (text " a  b ");
      equal_string ~expected:"" (text "\n   \n  ");
      equal_string ~expected:"one two" (text "\n  one\n\n   two  \n");
      equal_string ~expected:"  a b" (text "  a  \r\n  b"));
  it "should decode character references in text before trimming" (fun () ->
      equal_string ~expected:"a & b < c > \"d\" 'e'"
        (text "<p>a &amp; b &lt; c &gt; &quot;d&quot; &apos;e&apos;</p>");
      equal_string ~expected:"\xc2\xa0x\xc2\xa0" (text "<p>&nbsp;x&nbsp;</p>");
      equal_string ~expected:"AB\xe2\x9f\xa6"
        (text "<p>&#65;&#x42;&#x27e6;</p>");
      equal_string ~expected:"&bogus; & &#xZZ; &#0;"
        (text "<p>&bogus; & &#xZZ; &#0;</p>"))
