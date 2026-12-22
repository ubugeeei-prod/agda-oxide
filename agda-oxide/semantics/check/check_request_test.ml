let describe, require, equal_int, equal_string, same, fail =
  Test.(describe, require, equal_int, equal_string, same, fail)

let run () =
  describe "checker diagnostics" @@ fun it ->
  let check = Check_support_test.check in
  it "should reject surrogate character literals" (fun () ->
      let text = {|open import Agda.Builtin.Char
bad : Char
bad = '\xd800'
|} in
      match check text with
      | Error diagnostic ->
          equal_string ~expected:"a character literal cannot be a surrogate"
            diagnostic.message
      | Ok _ -> fail "a surrogate checked as a character");
  it "should report an out-of-range Nat before converting it to Word64"
    (fun () ->
      let source =
        "open import Agda.Builtin.Word\nw : Word64\nw = primWord64FromNat 0x1"
        ^ String.make 8192 '0' ^ "\n"
      in
      match check source with
      | Error { kind = Check.Resource; message; _ } ->
          equal_string ~expected:"literal is outside the supported range"
            message
      | Error diagnostic -> fail diagnostic.message
      | Ok _ -> fail "an out-of-range natural checked as a word");
  it "should exhaust the literal range instead of wrapping Nat arithmetic"
    (fun () ->
      let prelude =
        "open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Equality\n"
      in
      List.iter
        (fun claim ->
          match check (prelude ^ "wrong : " ^ claim ^ "\nwrong = refl\n") with
          | Error diagnostic ->
              Test.assert_eq ~expected:Check.Resource diagnostic.kind;
              equal_string ~expected:"literal is outside the supported range"
                diagnostic.message
          | Ok _ -> fail ("a wrapped natural proved " ^ claim))
        (let top = "0x" ^ String.make 8192 'F'
         and half = "0x1" ^ String.make 4096 '0' in
         [
           top ^ " + 1 ≡ 0"; "suc " ^ top ^ " ≡ 0"; half ^ " * " ^ half ^ " ≡ 0";
         ]);
      (* Past 2^128 the sums are exact, so a wrapped claim is a mismatch. *)
      List.iter
        (fun (claim, kind) ->
          match check (prelude ^ "claim : " ^ claim ^ "\nclaim = refl\n") with
          | Error diagnostic when kind = `Rejected ->
              Test.assert_eq ~expected:Check.Typing diagnostic.kind
          | Ok _ when kind = `Accepted -> ()
          | Error diagnostic -> fail diagnostic.message
          | Ok _ -> fail ("a wrapped natural proved " ^ claim))
        [
          ("340282366920938463463374607431768211455 + 1 ≡ 0", `Rejected);
          ( "340282366920938463463374607431768211455 + 1 ≡ \
             340282366920938463463374607431768211456",
            `Accepted );
          ( "18446744073709551616 * 18446744073709551616 ≡ \
             340282366920938463463374607431768211456",
            `Accepted );
          ("(340282366920938463463374607431768211456 < 1) ≡ false", `Accepted);
        ];
      match check (prelude ^ "floor : 0 - 1 ≡ 0\nfloor = refl\n") with
      | Ok _ -> ()
      | Error diagnostic -> fail diagnostic.message);
  it "should distinguish wide natural arithmetic from word truncation"
    (fun () ->
      let prelude =
        "open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Word\n\
         open import Agda.Builtin.Equality\n"
      in
      let claim lhs rhs =
        check (prelude ^ "p : " ^ lhs ^ " ≡ " ^ rhs ^ "\np = refl\n")
      in
      List.iter
        (fun (lhs, rhs) ->
          (match claim lhs rhs with
          | Ok _ -> ()
          | Error diagnostic -> fail diagnostic.message);
          match claim lhs "0" with
          | Error { kind = Check.Resource; _ } ->
              fail "unexpected resource failure"
          | Error _ -> ()
          | Ok _ -> fail ("natural wrapped: " ^ lhs))
        [
          ("4611686018427387903 + 1", "4611686018427387904");
          ("suc 4611686018427387903", "4611686018427387904");
          ("4294967296 * 4294967296", "18446744073709551616");
          ( "0b10000000000000000000000000000000000000000000000000000000000000000",
            "0x1_0000_0000_0000_0000" );
          ("primWord64ToNat (primWord64FromNat 18446744073709551617)", "1");
        ]);
  it "should charge string primitive work against the step budget" (fun () ->
      let text =
        "open import Agda.Builtin.String\n" ^ "payload : String\npayload = \""
        ^ String.make 16_384 'a' ^ "\"\n"
        ^ "joined : String\njoined = primStringAppend payload payload\n"
        ^ "open import Agda.Builtin.Equality\n" ^ "proof : joined ≡ \""
        ^ String.make 32_768 'a' ^ "\"\n" ^ "proof = refl\n"
      in
      let source = Source.of_string text in
      (match Check.run ~max_steps:8_000 source with
      | Error diagnostic ->
          require
            (diagnostic.kind = Check.Resource)
            "expected resource exhaustion"
      | Ok _ -> fail "appending string bytes exceeded the available steps");
      match check text with
      | Ok _ -> ()
      | Error diagnostic -> fail diagnostic.message);
  it "should ensure that diagnostics retain byte origins" (fun () ->
      (match check "-- λ\r\n\t\xff" with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Lexical) "wrong diagnostic category";
          equal_int ~expected:2 diagnostic.line;
          equal_int ~expected:9 diagnostic.column;
          equal_int ~expected:8 diagnostic.start
      | Ok _ -> fail "invalid UTF-8 checked");
      (match check "bad : Set\nbad = Set" with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Typing) "wrong typing category";
          equal_string ~expected:"Set₁ !=< Set" diagnostic.message;
          equal_int ~expected:2 diagnostic.line;
          equal_int ~expected:7 diagnostic.column
      | Ok _ -> fail "type-in-type was accepted");
      match check "x : Set₁\nx = (y" with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Syntax) "wrong syntax category";
          equal_int ~expected:2 diagnostic.line
      | Ok _ -> fail "an unclosed parenthesis parsed");
  it "should preserve each lexical error in the checker diagnostic" (fun () ->
      List.iter
        (fun (text, message) ->
          match check text with
          | Error diagnostic ->
              require
                (diagnostic.kind = Check.Lexical)
                "wrong diagnostic category";
              equal_string ~expected:message diagnostic.message;
              equal_int ~expected:1 diagnostic.line;
              equal_int ~expected:1 diagnostic.column
          | Ok _ -> fail "invalid source checked")
        [
          ("\001", "unexpected control character");
          ("{- unclosed", "unterminated block comment");
          ("\"unclosed", "unterminated literal");
          ("{! unclosed", "unterminated goal");
        ]);
  it "should locate malformed UTF-8 after a line break or a leading BOM"
    (fun () ->
      List.iter
        (fun (prefix, line) ->
          match check (prefix ^ "\xff") with
          | Error diagnostic ->
              Test.assert_eq ~expected:Check.Lexical diagnostic.kind;
              equal_int ~expected:(String.length prefix) diagnostic.start;
              equal_int ~expected:line diagnostic.line;
              equal_int ~expected:1 diagnostic.column
          | Ok _ -> fail "invalid UTF-8 checked")
        [ ("-- x\n", 2); ("-- x\r", 2); ("\xef\xbb\xbf", 1) ]);
  it "should refuse references outside the checked metavariable arena"
    (fun () ->
      let checked = Result.get_ok (check "U : Set₁\nU = Set\n") in
      List.iter
        (fun index ->
          Test.invalid_argument (fun () ->
              ignore (Check.Hir.meta checked index)))
        [ -1; max_int ]);
  it "should ensure that syntax, goals, and budgets never become success"
    (fun () ->
      List.iter
        (fun text ->
          require (Result.is_error (check text)) "invalid source checked")
        [
          "{-# OPTIONS --safe #-}\npostulate A : Set";
          "x : Set\nx = ?";
          "x : Set\nx = x";
          "x : Set₁";
          "x = do y";
        ];
      match Check.run ~max_steps:0 (Source.of_string "U : Set₁\nU = Set") with
      | Error diagnostic ->
          require
            (diagnostic.kind = Check.Resource)
            "budget became a type error"
      | Ok _ -> fail "an exhausted check succeeded");
  it "should locate the declaration that exhausts the step budget" (fun () ->
      let source = "U : Set₁\nU = Set\n\nV : Set₁\nV = Set\n" in
      let failure steps =
        match Check.run ~max_steps:steps (Source.of_string source) with
        | Ok _ -> None
        | Error diagnostic ->
            require (diagnostic.kind = Check.Resource) "wrong diagnostic kind";
            Some diagnostic.line
      in
      let rec last_line steps line =
        match failure steps with
        | Some next ->
            require (next >= line) "a larger budget stopped earlier";
            last_line (steps + 1) next
        | None -> line
      in
      require (last_line 0 1 >= 4) "the later declaration was not located");
  it "should name the source limit that was exceeded" (fun () ->
      let message ~max_bytes text =
        match Check.scan ~max_bytes (Source.of_string text) with
        | Ok _ -> fail "an oversized source was accepted"
        | Error diagnostic -> diagnostic.message
      in
      Test.assert_eq ~expected:"source byte limit exceeded"
        (message ~max_bytes:2 "x y");
      Test.assert_eq ~expected:"source nesting limit exceeded"
        (message ~max_bytes:4096
           (String.concat "" (List.init 300 (fun _ -> "{-")))));
  it "should ensure that suppressed lexical messages do not become clean"
    (fun () ->
      let tokens = Lex.scan ~max_diagnostics:0 (Source.of_string "\xff") in
      match Check.lexical_diagnostic tokens with
      | Some diagnostic ->
          require
            (diagnostic.kind = Check.Lexical)
            "suppressed failure changed category"
      | None -> fail "suppressed lexical errors became clean");
  it "should ensure that checking reuses the exact syntax owner" (fun () ->
      let tokens =
        Result.get_ok (Check.scan (Source.of_string "U : Set₁\nU = Set"))
      in
      let syntax = Result.get_ok (Check.parse tokens) in
      let checked = Result.get_ok (Check.from_syntax syntax) in
      same syntax (Check.syntax checked);
      same tokens (Parse.tokens (Check.syntax checked));
      equal_int ~expected:1 (Check.declarations checked));
  it "should ensure that invalid constructors retain exact source locations"
    (fun () ->
      match check "data D : Set where\n  okay : D\n  bad : (D → D) → D\n" with
      | Error diagnostic ->
          require
            (diagnostic.kind = Check.Typing)
            "constructor failure lost its category";
          equal_int ~expected:3 diagnostic.line;
          equal_int ~expected:9 diagnostic.column
      | Ok _ -> fail "negative constructor passed source checking");
  it "should ensure that duplicate and universe-invalid datatypes never check"
    (fun () ->
      List.iter
        (fun text ->
          require (Result.is_error (check text)) "invalid datatype checked")
        [
          "data D : Set where\n  c : Set → D\n";
          "data D : Set where\n  c : D\n  c : D\n";
          "data D : Set where\n  D : D\n";
          "data D : Set where\n  c : D\nc : Set₁\nc = Set\n";
        ];
      require
        (Result.is_ok (check "U : Set₁\nU = Set\ndata D : U where\n  c : D\n"))
        "a checked universe alias was rejected";
      require
        (Result.is_ok
           (check "data D : Set → Set₁ where\n  c : (A : Set) → D A\n"))
        "an indexed family was rejected")
