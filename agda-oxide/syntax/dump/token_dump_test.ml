module Dump = Lossless_dump

let assert_eq, equal_string, raises = Test.(assert_eq, equal_string, raises)
let scan = Dump_support_test.scan

let register it =
  it "should spell every source byte in the tree rows of the token dump"
    (fun () ->
      (* token_dump.agda proves section-reads-back and lex.agda proves
         scan-lossless: the leaf rows, read back in order, are the source,
         and their ranges tile it. *)
      let hex c =
        match c with
        | '0' .. '9' -> Char.code c - 48
        | 'a' .. 'f' -> Char.code c - 87
        | _ -> Test.fail "bad hex digit"
      in
      let unquote row =
        let quote = String.index row '"' in
        let output = Buffer.create 16 in
        let rec read i =
          match row.[i] with
          | '"' -> ()
          | '\\' -> (
              match row.[i + 1] with
              | 'x' ->
                  Buffer.add_char output
                    (Char.chr ((hex row.[i + 2] * 16) + hex row.[i + 3]));
                  read (i + 4)
              | 'n' ->
                  Buffer.add_char output '\n';
                  read (i + 2)
              | 'r' ->
                  Buffer.add_char output '\r';
                  read (i + 2)
              | 't' ->
                  Buffer.add_char output '\t';
                  read (i + 2)
              | c ->
                  Buffer.add_char output c;
                  read (i + 2))
          | c ->
              Buffer.add_char output c;
              read (i + 1)
        in
        read (quote + 1);
        (String.sub row 0 quote, Buffer.contents output)
      in
      let range label =
        match String.split_on_char ' ' (String.trim label) with
        | [ _; span ] -> (
            match String.split_on_char '.' span with
            | [ first; _; stop ] -> (int_of_string first, int_of_string stop)
            | _ -> Test.fail "bad range")
        | _ -> Test.fail "bad row label"
      in
      let random = Random.State.make [| 0x6475_6d70 |] in
      (* Markup modes follow the bytes after [html⟦] under the option. *)
      let fragments =
        [|
          "<";
          "</";
          ">";
          "/>";
          "{";
          "}";
          "=";
          "\"";
          "a";
          " ";
          "\n";
          "\r\n";
          "\xe2\x9f\xa7";
          "html\xe2\x9f\xa6";
          "{-";
          "-}";
          "'";
          "\xff";
          "\xc3\xa9";
        |]
      in
      let markup = "{-# OPTIONS --html-syntax #-}\nhtml\xe2\x9f\xa6" in
      for round = 1 to 1500 do
        let bytes () =
          String.init (Random.State.int random 64) (fun _ ->
              Char.chr (Random.State.int random 256))
        in
        let text =
          match round mod 3 with
          | 0 -> bytes ()
          | 1 -> markup ^ bytes ()
          | _ ->
              markup
              ^ String.concat ""
                  (List.init (Random.State.int random 32) (fun _ ->
                       fragments.(Random.State.int random
                                    (Array.length fragments))))
        in
        let rows =
          Dump.render_tokens (scan text)
          |> String.split_on_char '\n'
          |> List.filter (fun row ->
                 String.length row > 4 && String.sub row 0 4 = "    ")
        in
        let position = ref 0 in
        let spelled = Buffer.create (String.length text) in
        List.iter
          (fun row ->
            let label, bytes = unquote row in
            let first, stop = range label in
            assert_eq ~expected:!position first;
            assert_eq ~expected:(String.length bytes) (stop - first);
            Buffer.add_string spelled bytes;
            position := stop)
          rows;
        assert_eq ~expected:(String.length text) !position;
        equal_string ~expected:text (Buffer.contents spelled)
      done);
  it "should keep the lexer's tokens and every byte through parsing" (fun () ->
      (* Parsing stores token intervals over the lexer's owner: the concrete
         tree keeps the same Lex.t, and the full dump spells every byte of
         generated programs, trivia and comments included. *)
      let random = Random.State.make [| 0x7061_7273 |] in
      let pick items =
        List.nth items (Random.State.int random (List.length items))
      in
      let declaration () =
        pick
          [
            "x : Set";
            "x = y";
            "f : A -> B";
            "f a = a";
            "postulate\n  A : Set";
            "data N : Set where\n  z : N";
            "{- note -}";
            "-- line";
            "g : {A : Set} -> A -> A";
            "g a = a";
          ]
      in
      let markup () =
        pick
          [
            "h = html⟦<p class=\"c\">text {y} <br/></p>⟧";
            "h = html⟦\n\
            \  <S fallback={<p>wait</p>}>\n\
             {- c -}\n\
            \  <b>{f x}</b>\n\
             </S>\n\
            \  ⟧";
            "h = f html⟦<a href={g {A} y}/>⟧ html⟦ t ⟧";
          ]
      in
      let program () =
        let option = Random.State.bool random in
        (if option then "{-# OPTIONS --html-syntax #-}\n" else "")
        ^ "module M where\n"
        ^ String.concat ""
            (List.init (Random.State.int random 8) (fun _ ->
                 (if option && Random.State.bool random then markup ()
                  else declaration ())
                 ^ pick [ "\n"; "\r\n"; "\n\n"; " \t\n" ]))
      in
      let parsed = ref 0 in
      for _ = 1 to 400 do
        let text = program () in
        let tokens = scan text in
        match Parse.parse tokens with
        | exception Parse.Error _ -> ()
        | tree ->
            incr parsed;
            Test.same tokens tree.tokens;
            let rows =
              Dump.render tree |> String.split_on_char '\n'
              |> List.filter (fun row ->
                     String.length row > 4
                     && String.sub row 0 4 = "    "
                     && String.contains row '"')
            in
            let spelled =
              String.concat ""
                (List.map
                   (fun row ->
                     let quote = String.index row '"' in
                     let body =
                       String.sub row (quote + 1) (String.length row - quote - 2)
                     in
                     Scanf.unescaped body)
                   rows)
            in
            equal_string ~expected:text spelled
      done;
      Test.require (!parsed > 150) "too few generated programs parsed");
  it "should snapshot original malformed bytes and lexical recovery" (fun () ->
      let tokens = scan "\239\187\191x = \255\000\t\r\n{- unfinished" in
      let dump = Dump.render_tokens tokens in
      Snap.check ~file:".snap/recovery.snap"
        ~path:"agda-oxide/syntax/dump/.snap/recovery.snap" dump);
  it "should report the byte ranges of unfinished literals and goals" (fun () ->
      List.iter
        (fun (source, diagnostic) ->
          let lines =
            Dump.render_tokens (scan source) |> String.split_on_char '\n'
          in
          match List.rev lines with
          | "" :: "concrete unavailable" :: actual :: _ ->
              equal_string ~expected:diagnostic actual
          | _ -> Test.fail "expected an unfinished token diagnostic")
        [
          ("\"unclosed", "lexical unterminated_literal 0..9");
          ("{! unclosed", "lexical unterminated_hole 0..11");
        ]);
  it "should allow a leaf at the exact nesting limit" (fun () ->
      let tokens = scan "x" in
      equal_string
        ~expected:(Dump.render_tokens tokens)
        (Dump.render_tokens ~max_depth:2 tokens);
      raises ~expected:"nesting budget"
        ~matches:(function
          | Dump.Resource_exhausted Nesting -> true | _ -> false)
        (fun () -> ignore (Dump.render_tokens ~max_depth:1 tokens)));
  it "should keep omitted lexical diagnostics visible" (fun () ->
      let tokens = Lex.scan ~max_diagnostics:0 (Source.of_string "\255") in
      equal_string
        ~expected:
          ("agx-ir lossless v1\ntree\n  root 0..1\n"
         ^ "    error/invalid 0..1 \"\\xff\"\n"
         ^ "lexical omitted 1\nconcrete unavailable\n")
        (Dump.render_tokens tokens))
