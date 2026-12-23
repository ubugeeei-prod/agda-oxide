let describe, require, assert_eq, equal_int, equal_string =
  Test.(describe, require, assert_eq, equal_int, equal_string)

let scan, significant = Lex_fixture_test.(scan, significant)

(* The position of the token that follows a prefix. Bulk skipping must give
   the same answer as advancing one scalar at a time. *)
let after prefix =
  let tokens = scan (prefix ^ "x") in
  let last = Lex.token tokens (Lex.count tokens - 1) in
  equal_int ~expected:(String.length prefix) last.#start;
  (last.#line, last.#column)

let () =
  describe "byte runs" @@ fun it ->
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
      done)
