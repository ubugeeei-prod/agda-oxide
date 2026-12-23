let describe, require, assert_eq, equal_int =
  Test.(describe, require, assert_eq, equal_int)

let scan, significant, preserves_every_byte =
  Lex_fixture_test.(scan, significant, preserves_every_byte)

let () =
  describe "Agda scanning" @@ fun it ->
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
  it "should scan dot runs as single dots despite the reserved dot words"
    (fun () ->
      let kinds text =
        let tokens = scan text in
        List.init (Lex.count tokens) (Lex.kind tokens)
      in
      assert_eq ~expected:[ Lex.Dot; Lex.Dot ] (kinds "..");
      assert_eq ~expected:[ Lex.Dot; Lex.Dot; Lex.Dot ] (kinds "...");
      assert_eq
        ~expected:[ "x"; "."; "."; "y"; "."; "."; "."; "|"; "z" ]
        (significant (scan "x..y ... | z")))
