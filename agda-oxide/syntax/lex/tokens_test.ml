let describe, require, assert_eq = Test.(describe, require, assert_eq)
let equal_int = Test.equal_int
let equal_string, raises = Test.(equal_string, raises)
let invalid_argument, failf = Test.(invalid_argument, failf)

let () =
  describe "token storage" @@ fun it ->
  let scan = Lex_fixture_test.scan in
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
  it "should refuse negative byte and diagnostic budgets" (fun () ->
      let source = Source.of_string "" in
      invalid_argument (fun () -> ignore (Lex.scan ~max_bytes:(-1) source));
      invalid_argument (fun () ->
          ignore (Lex.scan ~max_diagnostics:(-1) source)))
