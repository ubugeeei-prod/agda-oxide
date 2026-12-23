let describe, equal_int = Test.(describe, equal_int)
let scan, preserves_every_byte = Lex_fixture_test.(scan, preserves_every_byte)

let () =
  describe "lex" @@ fun it ->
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
      done)
