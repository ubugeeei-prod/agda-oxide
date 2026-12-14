let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, fail = Test.(equal_string, same, fail)

let () =
  describe "check" @@ fun it ->
  let check text = Check.run (Source.of_string text) in

  it "should check an operand once its result family ignores the value"
    (fun () ->
      let header =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
apply : {B : Nat → Set} → ((x : Nat) → B x) → (x : Nat) → B x
apply f x = f x
count : Nat → Nat
count zero = zero
count (suc n) = count n
keep : Nat → Nat
keep n = n
family : (n : Nat) → n ≡ n
family n = refl
|}
      in
      let run mode ?max_steps body =
        Check.run ~eval_mode:mode ?max_steps (Source.of_string (header ^ body))
      in
      let use arg = "result : Nat\nresult = apply keep " ^ arg ^ "\n" in
      let live = "live : 0 ≡ 0\nlive = apply family (count 8)\n" in
      let input = use "(count 1024)" ^ live in
      let fuel =
        Check.remaining_steps (Result.get_ok (run Core.Reference input))
      in
      let used = 100_000_000 - fuel in
      List.iter
        (fun mode ->
          let remaining text =
            Check.remaining_steps (Result.get_ok (run mode text))
          in
          equal_int ~expected:fuel (remaining (use "(count 1)" ^ live));
          equal_int ~expected:0
            (Check.remaining_steps
               (Result.get_ok (run mode ~max_steps:used input)));
          Test.assert_eq
            ~expected:
              (Result.get_error
                 (run Core.Reference ~max_steps:(used - 1) input))
            (Result.get_error (run mode ~max_steps:(used - 1) input));
          List.iter
            (fun bad ->
              let diagnostic = Result.get_error (run mode bad) in
              Test.assert_eq ~expected:Check.Typing diagnostic.kind)
            [ use "true"; "bad : 0 ≡ 0\nbad = apply family 1\n" ])
        [ Core.Reference; Core.Cached; Core.Native; Core.Projection ]);

  it "should project the right constructor field at the reference checking cost"
    (fun () ->
      let header =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Choice : Set where
  left right : Nat → Nat → Choice
pick : Choice → Nat
pick (left x _) = x
pick (right _ y) = y
a : pick (left 17 42) ≡ 17
a = refl
b : pick (right 17 42) ≡ 42
b = refl
|}
      in
      let check mode ?max_steps extra =
        Check.run ~eval_mode:mode ?max_steps (Source.of_string (header ^ extra))
      in
      let reference = Result.get_ok (check Core.Reference "") in
      let projected = Result.get_ok (check Core.Projection "") in
      require (Check.projection_hits projected >= 2) "missing projected fields";
      let left = Check.remaining_steps reference in
      equal_int ~expected:left (Check.remaining_steps projected);
      let used = 100_000_000 - left in
      Test.assert_eq
        ~expected:
          (Result.get_error (check Core.Reference ~max_steps:(used - 1) ""))
        (Result.get_error (check Core.Projection ~max_steps:(used - 1) ""));
      let bad = "bad : pick (right 17 42) ≡ 17\nbad = refl\n" in
      Test.assert_eq
        ~expected:(Result.get_error (check Core.Reference bad))
        (Result.get_error (check Core.Projection bad)));
  it
    "should confirm native type-family reductions with reference fuel and \
     diagnostics" (fun () ->
      let header =
        "open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Nat\n\
         F : Bool → Set\n\
         F false = Nat\n\
         F true = Bool\n"
      in
      let uses =
        String.concat ""
          (List.init 32 (fun i ->
               Printf.sprintf "v%d : F %s\nv%d = %s\n" i
                 (if i mod 2 = 0 then "false" else "true")
                 i
                 (if i mod 2 = 0 then "42" else "true")))
      in
      let run mode ?max_steps tail =
        Check.run ~eval_mode:mode ?max_steps
          (Source.of_string (header ^ uses ^ tail))
      in
      let reference = Result.get_ok (run Core.Reference "") in
      let fuel = Check.remaining_steps reference in
      List.iter
        (fun mode ->
          let checked = Result.get_ok (run mode "") in
          equal_int ~expected:fuel (Check.remaining_steps checked);
          let hits, native = Check.eval_hits checked in
          require (hits >= 32) "family reductions did not reach the cache";
          require
            (native > 0
            = (mode = Core.Native
              && Option.is_some (Word_select.compile ~if_false:0 ~if_true:1)))
            "unexpected native reduction count";
          Test.assert_eq
            ~expected:
              (Result.get_error (run Core.Reference "bad : F true\nbad = 42\n"))
            (Result.get_error (run mode "bad : F true\nbad = 42\n"));
          let steps = 100_000_000 - fuel - 1 in
          Test.assert_eq
            ~expected:
              (Result.get_error (run Core.Reference ~max_steps:steps ""))
            (Result.get_error (run mode ~max_steps:steps "")))
        [ Core.Cached; Core.Native ]);
  it "should preserve open and opaque heads after earlier concrete reductions"
    (fun () ->
      let prefix =
        "open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Equality\n\
         F : Bool → Set\n\
         F false = Nat\n\
         F true = Bool\n"
      in
      let warm =
        String.concat ""
          (List.init 12 (fun i -> Printf.sprintf "a%d : F false\na%d = 3\n" i i))
      in
      List.iter
        (fun tail ->
          let source = Source.of_string (prefix ^ warm ^ tail) in
          let error mode =
            Result.get_error (Check.run ~eval_mode:mode source)
          in
          let reference = error Core.Reference in
          List.iter
            (fun mode -> Test.assert_eq ~expected:reference (error mode))
            [ Core.Cached; Core.Native ])
        [
          "bad : (b : Bool) → F b ≡ Nat\nbad b = refl\n";
          "opaque\n\
          \  G : Bool → Set\n\
          \  G false = Nat\n\
          \  G true = Bool\n\
           bad : G false ≡ Nat\n\
           bad = refl\n";
        ]);
  let fixture name =
    In_channel.with_open_bin
      ("../../../.x/fixtures/owned/" ^ name)
      In_channel.input_all
  in

  let definitions name expected =
    match check (fixture name) with
    | Ok result -> equal_int ~expected (Check.declarations result)
    | Error error -> fail error.message
  in

  let refutations declaration =
    "open import Agda.Builtin.Equality\n"
    ^ "open import Agda.Builtin.Nat renaming (Nat to ℕ)\n"
    ^ "open import Agda.Builtin.Bool using (Bool)\n"
    ^ "record Hidden (A : Set) : Set where\n" ^ declaration
    ^ {|
data Answer : Set where
  accepted denied : (ℕ → Hidden ℕ) → Answer
|}
  in
  it "should ensure that owned fixtures check in process" (fun () ->
      definitions "identity.agda" 2;
      definitions "nat.agda" 6;
      definitions "recursive_nat.agda" 10;
      definitions "sort_shadow.agda" 4;
      definitions "split_order_fields.agda" 17;
      definitions "trailing_hidden_bound.agda" 5;
      definitions "builtin_modules.agda" 8;
      definitions "own_natural.agda" 7;
      definitions "index_cycles.agda" 9;
      definitions "irrelevant_definitions.agda" 12;
      definitions "abstracted_fields.agda" 43;
      definitions "scoped_helpers.agda" 13;
      definitions "solvable_metas.agda" 55;
      definitions "positivity_accepted.agda" 32;
      definitions "inductivity_declared.agda" 15;
      definitions "candidate_constructors.agda" 7;
      definitions "opened_fields.agda" 12;
      definitions "sized_recursion.agda" 60);
  it "should let a module see the builtins of the modules checked before it"
    (fun () ->
      (* As in pinned Agda, the session binds NATURAL once, and a later
         module that does not import the binding still folds its numerals. *)
      let load name =
        let path = String.map (function '.' -> '/' | c -> c) name ^ ".agda" in
        match fixture path with
        | text -> Check.Loaded (path, Source.of_string text, Check.No_library)
        | exception Sys_error _ -> Check.Missing
      in
      let siblings imports =
        Check.run ~load ~path:"Siblings.agda"
          (Source.of_string
             ("module Siblings where\n"
             ^ String.concat ""
                 (List.map (fun name -> "import " ^ name ^ "\n") imports)))
      in
      (match
         Check.run ~load ~path:"sibling_builtins.agda"
           (Source.of_string (fixture "sibling_builtins.agda"))
       with
      | Ok result -> equal_int ~expected:1 (Check.declarations result)
      | Error error -> fail error.message);
      (match siblings [ "Agda.Builtin.Nat"; "sibling_builtins.own_nat" ] with
      | Error diagnostic ->
          Test.assert_eq ~expected:(Some "sibling_builtins/own_nat.agda")
            diagnostic.file;
          equal_string ~expected:"duplicate binding for builtin NATURAL"
            diagnostic.message
      | Ok _ -> fail "a session bound NATURAL twice");
      match siblings [ "sibling_builtins.own_nat"; "Agda.Builtin.Nat" ] with
      | Error diagnostic ->
          Test.assert_eq ~expected:None diagnostic.file;
          equal_string
            ~expected:
              "duplicate binding for builtin NATURAL through the import of \
               Agda.Builtin.Nat"
            diagnostic.message
      | Ok _ -> fail "a session bound NATURAL twice");
  it "should ensure that the negative fixture fails for the oracle's reason"
    (fun () ->
      match check (fixture "wrong_type.agda") with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Typing) "wrong diagnostic category";
          equal_string ~expected:"Bool !=< Nat" diagnostic.message
      | Ok _ -> fail "a boolean checked as a natural");
  it "should ensure that a clause on a record field splits it first" (fun () ->
      (* Pinned Agda leaves [h x (checked false)] stuck on [x]. *)
      match check (fixture "split_order_stuck.agda") with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Typing) "wrong diagnostic category";
          equal_string
            ~expected:
              "h x (checked false) ≡ h x (checked false) !=< h x (checked \
               false) ≡ false"
            diagnostic.message
      | Ok _ -> fail "a stuck clause reduced");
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
        "an indexed family was rejected");
  it "should preserve a refused import instead of trying the embedded module"
    (fun () ->
      let source = Source.of_string "open import Agda.Builtin.Nat" in
      List.iter
        (fun refusal ->
          let load _ = Check.Refused refusal in
          match Check.run ~load source with
          | Error diagnostic ->
              require
                (diagnostic.kind = Check.Import_error refusal)
                "the import refusal lost its cause";
              require (diagnostic.source = None)
                "a refused read acquired a source snapshot"
          | Ok _ -> fail "the embedded module masked the refused read")
        [ Check.Import_read "unreadable import"; Check.Import_limit "Nat.agda" ]);
  it "should ensure that imports resolve through the loader, then the library"
    (fun () ->
      let load = function
        | "Local" ->
            Check.Loaded
              ( "Local.agda",
                Source.of_string "module Local where\nU : Set₁\nU = Set\n",
                Check.No_library )
        | "Broken" ->
            Check.Loaded
              ( "Broken.agda",
                Source.of_string "module Broken where\nb : Set\nb = Set\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let run text = Check.run ~load (Source.of_string text) in
      require
        (Result.is_ok
           (run
              "open import Local\n\
               open import Agda.Builtin.Nat\n\
               V : U\n\
               V = Nat\n"))
        "a loaded module and a builtin module did not resolve";
      (match run "open import Broken\n" with
      | Error diagnostic ->
          require
            (diagnostic.file = Some "Broken.agda")
            "the failing file was lost";
          (match diagnostic.source with
          | Some source ->
              equal_string ~expected:"module Broken where\nb : Set\nb = Set\n"
                (Source.bytes source)
          | None -> fail "the imported diagnostic lost its source owner");
          equal_int ~expected:3 diagnostic.line
      | Ok _ -> fail "an ill-typed import was accepted");
      match check "open import Local\n" with
      | Error diagnostic ->
          equal_string ~expected:"module not found: Local" diagnostic.message
      | Ok _ -> fail "a module resolved without a loader");
  it "should report the imported module's warning at each direct import"
    (fun () ->
      let leaf =
        {|{-# OPTIONS -WnoUserWarning #-}
module Leaf where
{-# WARNING_ON_IMPORT "old warning" #-}
{-# WARNING_ON_IMPORT "Use \"fresh\" instead.\nSee the guide." #-}
|}
      in
      let load = function
        | "Leaf" ->
            Check.Loaded ("Leaf.agda", Source.of_string leaf, Check.No_library)
        | "Applied" ->
            Check.Loaded
              ( "Applied.agda",
                Source.of_string
                  "module Applied (A : Set) where\n\
                   postulate value : A\n\
                   {-# WARNING_ON_IMPORT \"Use another module\" #-}\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let message = "[UserWarning] Use \"fresh\" instead.\nSee the guide." in
      let warnings ~path text =
        Check.run ~path ~load (Source.of_string text)
        |> Result.map (fun result ->
               List.map
                 (fun (warning : Check.diagnostic) ->
                   (warning.line, warning.column, warning.message))
                 (Check.warnings result))
      in
      Test.assert_eq ~expected:(Ok []) (warnings ~path:"Leaf.agda" leaf);
      Test.assert_eq
        ~expected:(Ok [ (2, 1, message); (3, 8, message) ])
        (warnings ~path:"Root.agda"
           "module Root where\nopen import Leaf\nimport Leaf as Old\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings ~path:"Root.agda"
           "{-# OPTIONS -WnoUserWarning #-}\nmodule Root where\nimport Leaf\n");
      Test.assert_eq
        ~expected:(Ok [ (3, 19, "[UserWarning] Use another module") ])
        (warnings ~path:"Root.agda"
           "module Root where\n\
            postulate A : Set\n\
            open {- remark -} import Applied A\n"));
  it "should obey the importing module's user-warning error mode" (fun () ->
      let load = function
        | "Leaf" ->
            Check.Loaded
              ( "Leaf.agda",
                Source.of_string
                  "module Leaf where\n{-# WARNING_ON_IMPORT \"Use Fresh\" #-}\n",
                Check.No_library )
        | "Fresh" ->
            Check.Loaded
              ( "Fresh.agda",
                Source.of_string "module Fresh where\n",
                Check.No_library )
        | "WithUsageWarning" ->
            Check.Loaded
              ( "WithUsageWarning.agda",
                Source.of_string
                  "module WithUsageWarning where\n\
                   postulate T : Set\n\
                   {-# WARNING_ON_USAGE T \"Use another type\" #-}\n",
                Check.No_library )
        | "Relay" ->
            Check.Loaded
              ( "Relay.agda",
                Source.of_string
                  "module Relay where\nopen import WithUsageWarning public\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let check name =
        Check.run ~path:"Root.agda" ~load
          (Source.of_string
             ("{-# OPTIONS -W ignore -WUserWarning -Werror #-}\n\
               module Root where\n\
               open import " ^ name ^ "\n"))
      in
      require (Result.is_ok (check "Fresh")) "an ordinary import warned";
      (match check "Leaf" with
      | Error diagnostic ->
          equal_string ~expected:"[UserWarning] Use Fresh" diagnostic.message;
          equal_int ~expected:3 diagnostic.line;
          equal_int ~expected:1 diagnostic.column
      | Ok _ -> fail "the import warning was accepted in error mode");
      match check "Relay" with
      | Error diagnostic ->
          equal_string
            ~expected:
              "unsupported: --warning=error, as agx does not decide the \
               warning UserWarning here"
            diagnostic.message
      | Ok _ -> fail "the import brought a usage warning that agx cannot decide");
  it "should reject a malformed warning-on-import pragma" (fun () ->
      match check "{-# WARNING_ON_IMPORT Deprecated #-}\n" with
      | Error diagnostic ->
          equal_string ~expected:"WARNING_ON_IMPORT expects one string literal"
            diagnostic.message
      | Ok _ -> fail "an unquoted warning message was accepted");
  it "should reject a warning message with a bad escape" (fun () ->
      (* Agda 2.8.0: "Lexical error in string or character literal: bad
         escape code". *)
      match
        check "f : Set₁\nf = Set\n{-# WARNING_ON_USAGE f \"bad \\q\" #-}\n"
      with
      | Error diagnostic ->
          equal_string ~expected:"WARNING_ON_USAGE: unrecognized escape"
            diagnostic.message
      | Ok _ -> fail "a malformed warning message was accepted");
  it "should charge for repeated import warning text" (fun () ->
      let leaf =
        Source.of_string
          ("module Leaf where\n{-# WARNING_ON_IMPORT \"" ^ String.make 512 'x'
         ^ "\" #-}\n")
      in
      let load = function
        | "Leaf" -> Check.Loaded ("Leaf.agda", leaf, Check.No_library)
        | _ -> Check.Missing
      in
      let check options =
        Check.run ~max_steps:800 ~path:"Root.agda" ~load
          (Source.of_string
             (options ^ "module Root where\nimport Leaf\nimport Leaf\n"))
      in
      (match check "" with
      | Error { kind = Check.Resource; _ } -> ()
      | Error diagnostic -> fail diagnostic.message
      | Ok _ -> fail "repeated warning messages exceeded the checking budget");
      require
        (Result.is_ok (check "{-# OPTIONS -WnoUserWarning #-}\n"))
        "a suppressed warning spent its reporting budget");
  it "should attach usage warnings to the resolved definition" (fun () ->
      let leaf =
        {|module Leaf where
postulate T : Set
postulate old : T → T
before = old
{-# WARNING_ON_USAGE old "Use fresh instead" #-}
after = old
|}
      in
      let load = function
        | "Leaf" ->
            Check.Loaded ("Leaf.agda", Source.of_string leaf, Check.No_library)
        | _ -> Check.Missing
      in
      let warnings ~path source =
        match Check.run ~path ~load (Source.of_string source) with
        | Error diagnostic -> fail diagnostic.message
        | Ok checked ->
            List.map
              (fun (warning : Check.diagnostic) ->
                Printf.sprintf "%d:%d %s" warning.line warning.column
                  warning.message)
              (Check.warnings checked)
      in
      let message = "[UserWarning] Use fresh instead" in
      equal_string ~expected:("6:9 " ^ message)
        (String.concat "\n" (warnings ~path:"Leaf.agda" leaf));
      equal_string
        ~expected:("3:13 " ^ message ^ "\n4:12 " ^ message)
        (String.concat "\n"
           (warnings ~path:"Root.agda"
              {|module Root where
open import Leaf renaming (old to renamed)
qualified = Leaf.old
renamed₁ = renamed
shadowed : (old : T → T) → T → T
shadowed old = old
|})));
  it "should report usage warnings for constructor terms and projections"
    (fun () ->
      match
        Check.run ~path:"Uses.agda"
          (Source.of_string
             {|module Uses where
data D : Set where
  old : D
{-# WARNING_ON_USAGE old "Use another constructor" #-}
make : D
make = old
copy : D → D
copy old = old

record R : Set where
  field oldField : D
open R
{-# WARNING_ON_USAGE R.oldField "Use another field" #-}
take : R → D
take r = r .oldField
|})
      with
      | Error diagnostic -> fail diagnostic.message
      | Ok checked ->
          let warnings =
            List.map
              (fun (warning : Check.diagnostic) ->
                (warning.line, warning.column, warning.message))
              (Check.warnings checked)
          in
          Test.assert_eq
            ~expected:
              [
                (6, 8, "[UserWarning] Use another constructor");
                (8, 12, "[UserWarning] Use another constructor");
                (15, 13, "[UserWarning] Use another field");
              ]
            warnings);
  it "should report both warnings when a synonym selects a constructor"
    (fun () ->
      let source =
        {|module Uses where
module Wanted where
  data T : Set where old : T
module Other where
  data U : Set where old : U
  {-# WARNING_ON_USAGE old "Wrong candidate" #-}
open Wanted
open Other
before : T
before = old
{-# WARNING_ON_USAGE Wanted.old "Constructor" #-}
pattern alias = old
{-# WARNING_ON_USAGE alias "Synonym" #-}
use : T
use = alias
identity : T → T
identity alias = old
|}
      in
      let source = Source.of_string source in
      let diagnostics = function
        | Error diagnostic -> fail diagnostic.Check.message
        | Ok checked ->
            Check.warnings checked
            |> List.map (fun (warning : Check.diagnostic) ->
                   Printf.sprintf "%02d:%02d %s" warning.line warning.column
                     warning.message)
            |> List.sort String.compare |> String.concat "\n"
      in
      equal_string
        ~expected:
          "10:10 [UserWarning] Constructor\n\
           15:07 [UserWarning] Constructor\n\
           15:07 [UserWarning] Synonym\n\
           17:10 [UserWarning] Constructor\n\
           17:10 [UserWarning] Synonym\n\
           17:18 [UserWarning] Constructor"
        (diagnostics (Check.run ~path:"Uses.agda" source));
      let load = function
        | "Uses" -> Check.Loaded ("Uses.agda", source, Check.No_library)
        | _ -> Check.Missing
      in
      let importer =
        Source.of_string
          "module Root where\n\
           open import Uses\n\
           call : Wanted.T → Wanted.T\n\
           call alias = alias\n"
      in
      equal_string
        ~expected:
          "04:06 [UserWarning] Constructor\n\
           04:06 [UserWarning] Synonym\n\
           04:14 [UserWarning] Constructor\n\
           04:14 [UserWarning] Synonym"
        (diagnostics (Check.run ~path:"Root.agda" ~load importer)));
  it "should reuse a leading import only while its dependency bytes match"
    (fun () ->
      let exercise from_cache =
        let dependency = ref "module Bridge where\npostulate T : Set\n" in
        let dependency_path = ref (Some "Bridge.agda") in
        let common =
          let identities =
            List.init 256 (fun i ->
                Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
          in
          Source.of_string
            ("module Common where\n\
              open import Bridge public\n\
              {-# WARNING_ON_IMPORT \"Use a newer module\" #-}\n\
              {-# WARNING_ON_USAGE T \"Use a newer type\" #-}\n"
            ^ String.concat "" identities)
        in
        let load = function
          | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
          | "Bridge" -> (
              match !dependency_path with
              | Some path ->
                  Check.Loaded
                    (path, Source.of_string !dependency, Check.No_library)
              | None -> Check.Missing)
          | _ -> Check.Missing
        in
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let compare ?(body = "x") ~max_steps name =
          let text =
            Printf.sprintf
              "module %s where\nopen import Common\nid : T → T\nid x = %s\n"
              name body
          in
          let syntax =
            Result.get_ok
              (Result.bind (Check.scan (Source.of_string text)) Check.parse)
          in
          let path = name ^ ".agda" in
          let summarize =
            Result.map (fun result ->
                ( Check.declarations result,
                  Check.remaining_steps result,
                  List.map
                    (fun (warning : Check.diagnostic) -> warning.message)
                    (Check.warnings result) ))
          in
          let fresh =
            Check.from_syntax ~max_steps ~path ~load syntax |> summarize
          in
          let cached =
            from_cache ~max_steps ~path ~load ~speculate syntax |> summarize
          in
          Test.assert_eq ~expected:fresh cached;
          cached
        in
        let accept name =
          let _, _, warnings =
            Result.get_ok (compare ~max_steps:100_000 name)
          in
          Test.assert_eq
            ~expected:
              [
                "[UserWarning] Use a newer module";
                "[UserWarning] Use a newer type";
                "[UserWarning] Use a newer type";
              ]
            warnings
        in
        accept "First";
        accept "Second";
        equal_int ~expected:0 !validations;
        accept "Third";
        equal_int ~expected:1 !validations;
        equal_int ~expected:0 !rewinds;
        require
          (Result.is_error (compare ~max_steps:0 "Limited"))
          "a warmed import bypassed the step budget";
        require
          (Result.is_error (compare ~max_steps:100_000 "Bridge"))
          "a warmed import hid an import cycle";
        equal_int ~expected:1 !validations;
        dependency := "module Bridge where\npostulate Other : Set\n";
        require
          (Result.is_error (compare ~max_steps:100_000 "Changed"))
          "a changed transitive dependency used the original definitions";
        equal_int ~expected:2 !validations;
        equal_int ~expected:1 !rewinds;
        dependency := "module Bridge where\npostulate T : Set\n";
        accept "Restored";
        equal_int ~expected:3 !validations;
        require
          (Result.is_error
             (compare ~body:"unknown" ~max_steps:100_000 "Invalid"))
          "a restored import hid an invalid declaration in the root";
        equal_int ~expected:2 !rewinds;
        dependency_path := Some "alternate/Bridge.agda";
        accept "Moved";
        equal_int ~expected:3 !rewinds;
        dependency_path := None;
        require
          (Result.is_error (compare ~max_steps:100_000 "Missing"))
          "a cached import used a dependency that is no longer available";
        equal_int ~expected:4 !rewinds
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should reuse a leading import after OPTIONS or before the parameters"
    (fun () ->
      let common =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
        |> ( ^ ) "module Common where\n"
        |> Source.of_string
      in
      let load = function
        | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
        | _ -> Check.Missing
      in
      let exercise from_cache =
        let validations = ref 0 and rewinds = ref 0 in
        let speculate () =
          incr validations;
          ( load,
            fun () ->
              incr rewinds;
              load )
        in
        let compare ?(preamble = "") ?(parameters = "")
            ?(body = "open import Common\ng : (A : Set) → A → A\ng = f0\n") name
            =
          let text =
            preamble ^ "module " ^ name ^ parameters ^ " where\n" ^ body
          in
          let syntax =
            Check.scan (Source.of_string text)
            |> Result.get_ok |> Check.parse |> Result.get_ok
          in
          let path = name ^ ".agda" in
          let summarize = function
            | Ok result -> Ok (Check.declarations result)
            | Error (failure : Check.diagnostic) -> Error failure.message
          in
          let fresh =
            Check.from_syntax ~max_steps:100_000 ~path ~load syntax |> summarize
          in
          let cached =
            from_cache ~max_steps:100_000 ~path ~load ~speculate syntax
            |> summarize
          in
          Test.assert_eq ~expected:fresh cached;
          cached
        in
        let preamble = "{-# OPTIONS --no-sized-types #-}\n" in
        List.iter
          (fun name -> Test.assert_eq ~expected:(Ok 1) (compare ~preamble name))
          [ "First"; "Second"; "Third" ];
        equal_int ~expected:1 !validations;
        require
          (Result.is_error
             (compare ~preamble:"{-# OPTIONS --safe #-}\n" "Safe"))
          "a shared import hid the root's coinfective option";
        equal_int ~expected:2 !validations;
        equal_int ~expected:1 !rewinds;
        Test.assert_eq ~expected:(Ok 1)
          (compare
             ~preamble:(preamble ^ "open import Common\n")
             ~parameters:" (B : Set)" ~body:"g : B → B\ng = f0 B\n"
             "Parameterized");
        equal_int ~expected:3 !validations;
        Test.assert_eq ~expected:(Ok 1)
          (compare ~parameters:" (B : Set)" "Inside");
        ignore (compare ~preamble:"{-# NO_POSITIVITY_CHECK #-}\n" "Pragma");
        equal_int ~expected:3 !validations;
        equal_int ~expected:1 !rewinds
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should make room for repeated imports among one-time serial demands"
    (fun () ->
      let cache = Check.serial_import_cache () in
      let definitions =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
      in
      let load name =
        let source = Printf.sprintf "module %s where\n%s" name definitions in
        Check.Loaded (name ^ ".agda", Source.of_string source, Check.No_library)
      in
      let validated = ref [] in
      let speculate () =
        ( (fun name ->
            validated := name :: !validated;
            load name),
          fun () -> load )
      in
      let check name =
        let text = "module Root where\nopen import " ^ name ^ "\n" in
        let tokens = Source.of_string text |> Check.scan |> Result.get_ok in
        let syntax = Check.parse tokens |> Result.get_ok in
        Check.from_syntax_serial cache ~max_steps:100_000 ~path:"Root.agda"
          ~load ~speculate syntax
        |> Result.get_ok |> ignore
      in
      check "Saved";
      check "Saved";
      List.init 7 (Printf.sprintf "Cold%d") |> List.iter check;
      check "Shared";
      check "Shared";
      check "Shared";
      check "Saved";
      check "Cold6";
      check "Cold6";
      check "Cold0";
      check "Cold0";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold6"; "Saved"; "Shared" ]
        !validated;
      check "Cold0";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold0"; "Cold6"; "Saved"; "Shared" ]
        !validated;
      List.iter check [ "Cold2"; "Cold3"; "Cold4"; "Cold5" ];
      check "TooLate";
      check "TooLate";
      check "TooLate";
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Cold0"; "Cold6"; "Saved"; "Shared" ]
        !validated);
  it "should make room in a parallel batch for an import that repeats"
    (fun () ->
      let cache = Check.import_cache () in
      let definitions =
        List.init 256 (fun i ->
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        |> String.concat ""
      in
      let load name =
        let source = Printf.sprintf "module %s where\n%s" name definitions in
        Check.Loaded (name ^ ".agda", Source.of_string source, Check.No_library)
      in
      let validated = ref [] in
      let speculate () =
        ( (fun name ->
            validated := name :: !validated;
            load name),
          fun () -> load )
      in
      let check name =
        let text = "module Root where\nopen import " ^ name ^ "\n" in
        let syntax =
          Source.of_string text |> Check.scan |> Result.get_ok |> Check.parse
          |> Result.get_ok
        in
        Check.from_syntax_cached cache ~max_steps:100_000 ~path:"Root.agda"
          ~load ~speculate syntax
        |> Result.get_ok |> ignore
      in
      check "Saved";
      check "Saved";
      List.init 7 (Printf.sprintf "Cold%d") |> List.iter check;
      List.iter check [ "Shared"; "Shared"; "Shared"; "Saved" ];
      Test.assert_eq ~show:(String.concat " ") ~expected:[ "Saved"; "Shared" ]
        !validated;
      List.init 8 (Printf.sprintf "Late%d") |> List.iter check;
      List.iter check [ "Late7"; "Late7" ];
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Late7"; "Saved"; "Shared" ]
        !validated;
      List.init 5 (Printf.sprintf "Kept%d")
      |> List.iter (fun name -> List.iter check [ name; name ]);
      List.iter check [ "Bypassed"; "Bypassed"; "Bypassed"; "Kept0" ];
      Test.assert_eq ~show:(String.concat " ")
        ~expected:[ "Kept0"; "Late7"; "Saved"; "Shared" ]
        !validated);
  it "should restore a solved Word64 literal from a checked import" (fun () ->
      let common =
        let declarations =
          List.init 256 (fun i ->
              Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i)
        in
        Source.of_string
          ({|module Common where
open import Agda.Builtin.Word public
open import Agda.Builtin.Equality public
same : primWord64FromNat 4294967296 ≡ _
same = refl
|}
          ^ String.concat "" declarations)
      in
      let load = function
        | "Common" -> Check.Loaded ("Common.agda", common, Check.No_library)
        | _ -> Check.Missing
      in
      let exercise from_cache =
        let validations = ref 0 in
        let speculate () =
          incr validations;
          (load, fun () -> fail "restoring a word forced a fresh check")
        in
        List.iter
          (fun root ->
            let source =
              Source.of_string
                ("module " ^ root ^ " where\n"
               ^ {|open import Common
use : primWord64FromNat 4294967296 ≡ primWord64FromNat 4294967296
use = same
|}
                )
            in
            let syntax =
              Check.scan source |> Result.get_ok |> Check.parse |> Result.get_ok
            in
            let checked =
              from_cache ~max_steps:100_000 ~path:(root ^ ".agda") ~load
                ~speculate syntax
              |> Result.get_ok
            in
            equal_int ~expected:1 (Check.declarations checked))
          [ "First"; "Second"; "Third" ];
        equal_int ~expected:1 !validations
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should check imports that exceed the cache capacity without saving them"
    (fun () ->
      let support =
        List.init 256 (Printf.sprintf "import Support%d\n") |> String.concat ""
      in
      let load name =
        let header = "module " ^ name ^ " where\n" in
        let definition = "U : Set₁\nU = Set\n" in
        let text =
          if name = "Large" then
            "--" ^ String.make (1024 * 1024) 'x' ^ "\n" ^ header ^ definition
          else if name = "Many" then header ^ support ^ definition
          else if String.starts_with ~prefix:"Support" name then header
          else header ^ definition
        in
        Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
      in
      let speculate () = fail "a refused cache entry was restored" in
      let check from_cache name root =
        let syntax =
          Source.of_string
            ("module " ^ root ^ " where\nopen import " ^ name
           ^ "\nV : Set₁\nV = U\n")
          |> Check.scan |> Result.get_ok |> Check.parse |> Result.get_ok
        in
        let result =
          from_cache ~max_steps:100_000 ~path:(root ^ ".agda") ~load ~speculate
            syntax
        in
        equal_int ~expected:1 (Check.declarations (Result.get_ok result))
      in
      let exercise from_cache =
        List.iter
          (fun name ->
            List.iter (check from_cache name) [ "First"; "Second"; "Third" ])
          [ "Large"; "Many" ];
        for index = 0 to 8 do
          check from_cache ("Imported" ^ string_of_int index) "Root"
        done
      in
      exercise (Check.from_syntax_cached (Check.import_cache ()));
      exercise (Check.from_syntax_serial (Check.serial_import_cache ())));
  it "should keep erasure available to syntax consumers and require --erasure"
    (fun () ->
      let text = "variable\n  @0 ℓ : Level\nf : Set\nf = f" in
      let assert_refusal result =
        match result with
        | Error diagnostic ->
            require
              (diagnostic.Check.kind = Check.Typing)
              "erasure became a syntax error";
            equal_string
              ~expected:
                "[AttributeKindNotEnabled] The `@0` annotation is only \
                 accepted with the --erasure option."
              diagnostic.message;
            diagnostic
        | Ok _ -> fail "an erasure annotation became a checked declaration"
      in
      let tokens = Result.get_ok (Check.scan (Source.of_string text)) in
      let syntax = Result.get_ok (Check.parse tokens) in
      let diagnostic = assert_refusal (Check.from_syntax syntax) in
      equal_int ~expected:2 diagnostic.line;
      equal_int ~expected:3 diagnostic.column;
      let load name =
        if name = "Erased" then
          Check.Loaded
            ( "Erased.agda",
              Source.of_string "module Erased where\n  f : (@0 A : Set) → A\n",
              Check.No_library )
        else Check.Missing
      in
      let imported =
        assert_refusal (Check.run ~load (Source.of_string "open import Erased"))
      in
      require
        (imported.file = Some "Erased.agda")
        "erasure lost its import origin";
      equal_int ~expected:2 imported.line;
      (match
         check
           "{-# OPTIONS --erasure #-}\n\
            open import Agda.Primitive\n\
            variable\n\
           \  @0 ℓ : Level\n\
            f : Set ℓ → Set ℓ\n\
            f A = A"
       with
      | Error diagnostic -> fail diagnostic.message
      | Ok _ -> ());
      match
        check "{-# OPTIONS --erasure #-}\ndata One : Set where\n  unit : One"
      with
      | Error diagnostic -> fail diagnostic.message
      | Ok _ -> ());
  it "should require an eligible record type for unit eta" (fun () ->
      let proof declaration type_ =
        "open import Agda.Builtin.Equality\n" ^ declaration ^ "\nproof : "
        ^ type_ ^ "\nproof _ _ = refl\n"
      in
      let accept source =
        match check source with
        | Ok _ -> ()
        | Error diagnostic -> fail diagnostic.message
      in
      accept (proof "open import Agda.Builtin.Unit" "(x y : ⊤) → x ≡ y");
      accept
        (proof "record Tag (A : Set) : Set where"
           "{A : Set} (x y : Tag A) → x ≡ y");
      let reject source =
        match check source with
        | Error diagnostic -> (
            require (diagnostic.kind = Check.Typing) "expected a type error";
            let message = diagnostic.message in
            match String.index_opt message '!' with
            | Some index
              when index + 3 <= String.length message
                   && String.sub message index 3 = "!=<" ->
                ()
            | _ -> fail ("expected an equality type mismatch, got " ^ message))
        | Ok _ -> fail "distinct variables compared equal at a non-eta type"
      in
      reject
        (proof "record NoEta : Set where\n  no-eta-equality"
           "(x y : NoEta) → x ≡ y");
      reject
        (proof "record NoEta : Set where\n  no-eta-equality\n  eta-equality"
           "(x y : NoEta) → x ≡ y");
      reject
        (proof "data Single : Set where\n  one : Single"
           "(x y : Single) → x ≡ y");
      reject
        (proof "record Box : Set₁ where\n  field value : Set"
           "(x y : Box) → x ≡ y");
      reject (proof "" "{A : Set} (x y : A) → x ≡ y"));
  it "should compare functions into irrelevant records at constructor fields"
    (fun () ->
      let source =
        refutations "  field .carrier : A\n"
        ^ {|
proof : (f g : ℕ → Hidden ℕ) → accepted f ≡ accepted g
proof f g = refl
|}
      in
      match check source with
      | Ok _ -> ()
      | Error diagnostic -> fail diagnostic.message);
  it
    "should preserve Pi domains, relevant fields, no-eta, and constructor \
     identity" (fun () ->
      let reject source =
        match check source with
        | Error diagnostic ->
            require (diagnostic.kind = Check.Typing) "expected a type error";
            require
              (String.contains diagnostic.message '!')
              ("expected a mismatch, got " ^ diagnostic.message)
        | Ok _ -> fail "the two values should differ"
      in
      let proof =
        {|
proof : (f g : ℕ → Hidden ℕ) → accepted f ≡ accepted g
proof f g = refl
|}
      in
      reject (refutations "  field carrier : A\n" ^ proof);
      reject (refutations "  no-eta-equality\n  field .carrier : A\n" ^ proof);
      reject
        (refutations "  field .carrier : A\n"
        ^ {|
proof : (f g : ℕ → Hidden ℕ) → accepted f ≡ denied g
proof f g = refl
|}
        );
      reject
        (refutations "  field .carrier : A\n"
        ^ {|
proof : (f : ℕ → Hidden ℕ) (g : Bool → Hidden ℕ) → accepted f ≡ accepted g
proof f g = refl
|}
        ));
  it "should check literate code at the source positions in its document"
    (fun () ->
      let path = "Bad.lagda.md" in
      let source =
        Source.of_string
          "Bad header\n```agda\nmodule Bad where\nA : Set\nA = Set\n```\n"
      in
      let error = Result.get_error (Check.run ~path source) in
      Test.assert_eq ~expected:Check.Typing error.kind;
      equal_int ~expected:5 error.line;
      equal_int ~expected:5 error.column;
      same source (Option.get error.source);
      let error = Result.get_error (Check.run ~path ~max_bytes:20 source) in
      Test.assert_eq ~expected:Check.Resource error.kind;
      let wrong = Source.of_string "```agda\nmodule Other where\n```\n" in
      let mismatch = Result.get_error (Check.run ~path wrong) in
      require
        (Test.contains mismatch.message "does not match the file name")
        "a literate module name was unchecked";
      List.iter
        (fun text ->
          let error =
            Result.get_error (Check.run ~path (Source.of_string text))
          in
          Test.assert_eq ~expected:Check.Lexical error.kind)
        [ ""; "Only prose\n"; "```agda\n-- only a comment\n" ]);
  it "should check every declaration through the end of literate code"
    (fun () ->
      let check_blocks path start stop =
        let prefix =
          String.concat "\n"
            [ "Notes"; start; "module End where"; stop; "more"; start; "" ]
        in
        let check tail = Check.run ~path (Source.of_string (prefix ^ tail)) in
        let checked = Result.get_ok (check "A : Set₁\nA = Set") in
        equal_int ~expected:1 (Check.declarations checked);
        let error = Result.get_error (check "A : Set\nA = Set") in
        Test.assert_eq ~expected:Check.Typing error.kind;
        equal_int ~expected:8 error.line;
        equal_int ~expected:5 error.column;
        Test.assert_eq ~expected:Check.Lexical
          (Result.get_error (check "{- never closed")).kind;
        Test.assert_eq ~expected:Check.Syntax
          (Result.get_error (check "A : (Set")).kind
      in
      check_blocks "End.lagda.md" "```agda" "```";
      check_blocks "End.lagda" "\\begin{code}" "\\end{code}";
      check_blocks "End.lagda.tex" "\\begin{code}" "\\end{code}");
  it "should infer a literate basename without either extension" (fun () ->
      let path = "Leaf.lagda.tex" in
      let source =
        Source.of_string
          "\\section{Leaf}\n\
           \\begin{code}\n\
           {-# OPTIONS --safe #-}\n\
           module _ where\n\
           U : Set₁\n\
           U = Set\n\
           \\end{code}\n"
      in
      let checked = Result.get_ok (Check.run ~path source) in
      equal_int ~expected:1 (Check.declarations checked);
      equal_string ~expected:"Leaf"
        (Check.module_name ~path (Check.syntax checked));
      let load _ = Check.Loaded (path, source, Check.No_library) in
      let bad =
        Result.get_error
          (Check.run ~load
             (Source.of_string "module Root where\nimport Other\n"))
      in
      require
        (Test.contains bad.message "inferred module name Leaf instead of Other")
        "an anonymous imported module lost its basename");
  it "should stop resolving literate sources on a refused read" (fun () ->
      let path = Filename.concat "lib" "Leaf.lagda" in
      let read candidate =
        if candidate = path then Check.Refused (Check.Import_limit path)
        else if Filename.check_suffix candidate ".agda" then Check.Missing
        else fail "read a fallback after a refused import"
      in
      Test.assert_eq ~expected:(Check.Refused (Check.Import_limit path))
        (Check.resolve_import ~roots:[ "lib" ] ~read "Leaf"));
  it "should refuse ambiguous source formats within a single import root"
    (fun () ->
      let path suffix = Filename.concat "lib" ("Leaf" ^ suffix) in
      let hit candidate =
        Check.Loaded (candidate, Source.of_string "", Check.No_library)
      in
      List.iter
        (fun (first, other) ->
          let read candidate =
            if candidate = path first || candidate = path other then
              hit candidate
            else Check.Missing
          in
          let load = Check.resolve_import ~roots:[ "lib" ] ~read in
          Test.assert_eq
            ~expected:(Check.Conflicting_sources (path first, path other))
            (load "Leaf");
          let error =
            Result.get_error
              (Check.run ~load
                 (Source.of_string "module Root where\nimport Leaf\n"))
          in
          Test.assert_eq ~expected:Check.Typing error.kind;
          equal_int ~expected:2 error.line;
          require
            (Test.contains error.message "[AmbiguousTopLevelModuleName]")
            "a conflicting format did not produce an ambiguity")
        [
          (".agda", ".lagda");
          (".agda", ".lagda.md");
          (".agda", ".lagda.tex");
          (".lagda", ".lagda.md");
          (".lagda", ".lagda.tex");
          (".lagda.md", ".lagda.tex");
        ];
      let refusal = Check.Refused (Check.Import_limit (path ".lagda")) in
      let read candidate =
        if candidate = path ".agda" then hit candidate
        else if candidate = path ".lagda" then refusal
        else fail "a refused ambiguity probe did not stop lookup"
      in
      Test.assert_eq ~expected:refusal
        (Check.resolve_import ~roots:[ "lib"; "other" ] ~read "Leaf"));
  it "should search roots in order and never read malformed module names"
    (fun () ->
      let reads = ref [] in
      let read path =
        reads := path :: !reads;
        if path = Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda")
        then
          Check.Loaded
            (path, Source.of_string "module A.B where\n", Check.No_library)
        else Check.Missing
      in
      let load = Check.resolve_import ~roots:[ "first"; "second" ] ~read in
      (match load "A.B" with
      | Check.Loaded (path, _, _) ->
          equal_string
            ~expected:
              (Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda"))
            path
      | _ -> fail "a module in the second root was not loaded");
      Test.assert_eq
        ~expected:
          [
            Filename.concat "first" ("A" ^ Filename.dir_sep ^ "B.agda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda.md");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda.tex");
          ]
        (List.rev !reads);
      reads := [];
      List.iter
        (fun name ->
          match load name with
          | Check.Missing -> ()
          | _ -> fail ("a malformed module name was resolved: " ^ name))
        [ "A..B"; ".A"; "A."; "A/B"; "A\\B"; "A\000B" ];
      Test.assert_eq ~expected:[] !reads)

let () =
  describe "check warnings" @@ fun it ->
  (* The names of the warnings that checking a module reports, or its error.
     [modules] are importable sources. *)
  let warnings ?(options = "") ?(modules = []) body =
    let load name =
      match List.assoc_opt name modules with
      | Some text ->
          Check.Loaded (name ^ ".agda", Source.of_string text, Check.No_library)
      | None -> Check.Missing
    in
    let source = Source.of_string (options ^ "module M where\n" ^ body) in
    match Check.run ~path:"M.agda" ~load source with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  let bool = "open import Agda.Builtin.Bool\n" in

  it "should report a pattern variable named as a hidden constructor" (fun () ->
      let data = "module A where\n  data B : Set where\n    x y : B\n" in
      Test.assert_eq ~expected:(Ok [ "[PatternShadowsConstructor]" ])
        (warnings (data ^ "f : A.B → A.B\nf x = x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (data ^ "open A\nf : B → B\nf x = x\nf y = x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (data ^ "f : A.B → A.B\nf z = z\n"));
      (* Agda types [x] by the clause's own patterns, where [T b] is stuck.
         Only the first clause's split makes it [A.B] in agx's case tree, so
         a fatal warning is left undecided, and none is shown. *)
      let stuck =
        bool ^ data
        ^ "T : Bool → Set\n\
           T true = A.B\n\
           T false = Bool\n\
           f : (b : Bool) → T b → Bool\n\
           f false y = y\n\
           f b x = b\n"
      in
      Test.assert_eq ~expected:(Ok []) (warnings stuck);
      let only =
        "{-# OPTIONS -W ignore -WPatternShadowsConstructor -W error #-}\n"
      in
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              PatternShadowsConstructor here")
        (warnings ~options:only stuck);
      (* Agda checks the variables after an absurd pattern too. *)
      Test.assert_eq
        ~expected:
          (Error
             "unsupported: --warning=error, as agx does not decide the warning \
              PatternShadowsConstructor here")
        (warnings ~options:only
           (data ^ "data E : Set where\nf : E → A.B → A.B\nf () x\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings ~options:only
           (data ^ "data E : Set where\nf : A.B → E → A.B\nf z ()\n")));
  it "should report clauses that are not exact under --exact-split" (fun () ->
      let same =
        bool
        ^ "same : Bool → Bool → Bool\n\
           same true true = true\n\
           same false false = true\n\
           same _ _ = false\n"
      in
      let exact =
        bool ^ "not : Bool → Bool\nnot true = false\nnot false = true\n"
      in
      let options = "{-# OPTIONS --exact-split #-}\n" in
      Test.assert_eq ~expected:(Ok [ "[CoverageNoExactSplit]" ])
        (warnings ~options same);
      Test.assert_eq ~expected:(Ok []) (warnings ~options exact);
      Test.assert_eq ~expected:(Ok []) (warnings same));

  it "should report repeated and ignored names in import directives" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[DuplicateUsing]" ])
        (warnings "open import Agda.Builtin.Bool using (true; true)\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings "open import Agda.Builtin.Bool using (true; false)\n");
      Test.assert_eq ~expected:(Ok [ "[UselessHiding]" ])
        (warnings "open import Agda.Builtin.Bool using (true) hiding (false)\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings "open import Agda.Builtin.Bool hiding (false)\n"));

  it "should report the warning of an imported module" (fun () ->
      let modules =
        [
          ("Old", "module Old where\n{-# WARNING_ON_IMPORT \"Old is old\" #-}\n");
          ("New", "module New where\n");
        ]
      in
      Test.assert_eq ~expected:(Ok [ "[UserWarning]" ])
        (warnings ~modules "import Old\n");
      Test.assert_eq ~expected:(Ok []) (warnings ~modules "import New\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings ~modules ~options:"{-# OPTIONS -WnoUserWarning #-}\n"
           "import Old\n"))

let () =
  describe "check opaque warnings" @@ fun it ->
  let warnings body =
    match
      Check.run ~path:"M.agda" (Source.of_string ("module M where\n" ^ body))
    with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  it "should report opaque blocks that affect nothing" (fun () ->
      Test.assert_eq
        ~expected:(Ok [ "[NotAffectedByOpaque]"; "[UselessOpaque]" ])
        (warnings "opaque\n  data D : Set where\n    c : D\n");
      Test.assert_eq ~expected:(Ok [])
        (warnings
           "opaque\n\
           \  f : Set₁\n\
           \  f = Set\n\
           \    where\n\
           \      data E : Set where\n"));
  it "should report transparent names in unfolding clauses" (fun () ->
      let defined = "g : Set₁\ng = Set\nopaque\n  f : Set₁\n  f = Set\n" in
      Test.assert_eq ~expected:(Ok [ "[UnfoldTransparentName]" ])
        (warnings (defined ^ "opaque\n  unfolding g\n  h : Set₁\n  h = g\n"));
      Test.assert_eq ~expected:(Ok [])
        (warnings (defined ^ "opaque\n  unfolding f\n  h : Set₁\n  h = f\n"));
      (* Pinned Agda resolves a constructor and a sort name, which belong to
         no opaque block. *)
      Test.assert_eq
        ~expected:(Ok [ "[UnfoldTransparentName]"; "[UnfoldTransparentName]" ])
        (warnings
           "data D : Set where\n\
           \  c : D\n\
            opaque\n\
           \  unfolding c Set\n\
           \  h : Set₁\n\
           \  h = Set\n"));
  (* Agda's [unambiguousConOrDef] only warns about the names it cannot use,
     so the block is still checked. *)
  it "should warn about unfolding names that are no unambiguous definitions"
    (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (warnings "opaque\n  unfolding missing\n  h : Set₁\n  h = Set\n");
      Test.assert_eq ~expected:(Ok [ "[UnfoldingWrongName]" ])
        (warnings
           "module P (A : Set) where\n\
           \  opaque\n\
           \    unfolding A\n\
           \    h : Set₁\n\
           \    h = Set\n");
      Test.assert_eq
        ~expected:(Ok [ "[UnfoldingWrongName]"; "[UnfoldingWrongName]" ])
        (warnings
           "data D : Set where\n\
           \  c : D\n\
            data E : Set where\n\
           \  c : E\n\
            pattern again = c\n\
            opaque\n\
           \  unfolding c again\n\
           \  h : Set₁\n\
           \  h = Set\n");
      Test.assert_eq ~expected:(Error "only opaque definitions can be unfolded")
        (warnings
           "postulate A : Set\n\
            variable x : A\n\
            opaque\n\
           \  unfolding x\n\
           \  h : Set₁\n\
           \  h = Set\n"))

let () =
  describe "check record field warnings" @@ fun it ->
  let check body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string
           ("{-# OPTIONS -Werror #-}\n\
             module M where\n\
             postulate\n\
            \  A : Set\n\
            \  z : A\n\
             record R : Set where\n\
            \  field a b : A\n" ^ body))
    with
    | Ok _ -> None
    | Error diagnostic -> Some diagnostic.message
  in
  it "should stop at the record field warnings under -Werror" (fun () ->
      Test.assert_eq
        ~expected:
          (Some "[TooManyFields] The record type R does not have the field c")
        (check "r : R\nr = record { a = z ; b = z ; c = z }\n");
      Test.assert_eq
        ~expected:(Some "[DuplicateFields] Duplicate field a in record")
        (check "r : R → R\nr x = record x { a = z ; a = z }\n");
      Test.assert_eq ~expected:None
        (check "r : R\nr = record { a = z ; b = z }\n"))

let () =
  describe "check ignored expression warnings" @@ fun it ->
  let warnings body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string
           ("module M where\n\
             data ⊥ : Set where\n\
             record R : Set₁ where\n\
            \  field a : Set\n" ^ body))
    with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) -> diagnostic.message)
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  it "should warn about what Agda scope checks and then ignores" (fun () ->
      Test.assert_eq
        ~expected:
          (Ok
             [
               "[AbsurdPatternRequiresAbsentRHS] The right-hand side must be \
                omitted if there is an absurd pattern, () or {}, in the \
                left-hand side.";
             ])
        (warnings "f : ⊥ → Set\nf () = Set\n");
      Test.assert_eq
        ~expected:
          (Ok
             [
               "[DuplicateFields] Duplicate field a in record";
               "[TooManyFields] The record type R does not have the fields c, b";
             ])
        (warnings "r : R\nr = record { a = ⊥ ; c = Set ; b = ⊥ ; a = Set }\n");
      Test.assert_eq ~expected:(Error "not in scope: nope")
        (warnings "r : R\nr = record { a = ⊥ ; b = nope }\n"))

let () =
  describe "check pragma warnings" @@ fun it ->
  let check ?(options = "") body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string (options ^ "module M where\n" ^ body))
    with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  let fatal flag = "{-# OPTIONS -W ignore -W" ^ flag ^ " -Werror #-}\n" in
  let defined = "postulate A : Set\nf : Set₁\nf = Set\n" in
  it "should report INLINE pragmas for unknown names and non-functions"
    (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (check "{-# INLINE g #-}\n");
      Test.assert_eq ~expected:(Ok [ "[UselessPragma]" ])
        (check (defined ^ "{-# NOINLINE A #-}\n"));
      Test.assert_eq ~expected:(Ok []) (check (defined ^ "{-# INLINE f #-}\n")));
  it "should report an unknown head of a display form" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[NotInScope]" ])
        (check "{-# DISPLAY plus a b = a #-}\n");
      Test.assert_eq ~expected:(Ok [])
        (check (defined ^ "{-# DISPLAY f = f #-}\n"));
      (* The rest of a display form is not checked. *)
      match
        check
          ~options:(fatal "InvalidDisplayForm")
          (defined ^ "{-# DISPLAY f = f #-}\n")
      with
      | Error message ->
          require
            (String.starts_with ~prefix:"unsupported: --warning=error" message)
            message
      | Ok _ -> fail "accepted an unchecked display form");
  it "should refuse pragmas whose names agx does not resolve as Agda" (fun () ->
      List.iter
        (fun pragma ->
          match check ~options:(fatal "UselessPragma") (defined ^ pragma) with
          | Error message ->
              require
                (String.starts_with ~prefix:"unsupported: --warning=error"
                   message)
                message
          | Ok _ -> fail ("accepted " ^ pragma))
        [
          "{-# STATIC f #-}\n";
          "{-# INLINE M.f #-}\n";
          "data D : Set where\n  c : D\n{-# INLINE c #-}\n";
          "{-# DISPLAY (f) = f #-}\n";
          "{-# OVERLAPPABLE f #-}\n";
        ];
      Test.assert_eq ~expected:(Ok []) (check (defined ^ "{-# STATIC f #-}\n")));
  it "should accept a resolved ETA pragma when useless pragmas are fatal"
    (fun () ->
      Test.assert_eq ~expected:(Ok [])
        (check ~options:(fatal "UselessPragma")
           "record S : Set where\n  coinductive\n  field s : S\n{-# ETA S #-}\n"))

let () =
  describe "check instance binder warnings" @@ fun it ->
  let check ?(options = "") body =
    match
      Check.run ~path:"M.agda"
        (Source.of_string (options ^ "module M where\n" ^ body))
    with
    | Ok checked ->
        Ok
          (List.map
             (fun (diagnostic : Check.diagnostic) ->
               List.hd (String.split_on_char ' ' diagnostic.message))
             (Check.warnings checked))
    | Error diagnostic -> Error diagnostic.message
  in
  let postulates = "postulate\n  A : Set\n  B : Set\n" in
  it "should report instance binders that instance search never uses" (fun () ->
      Test.assert_eq ~expected:(Ok [ "[InstanceArgWithExplicitArg]" ])
        (check (postulates ^ "postulate f : ⦃ x : A → B ⦄ → A\n"));
      Test.assert_eq ~expected:(Ok [ "[InstanceNoOutputTypeName]" ])
        (check (postulates ^ "postulate g : ⦃ x : Set ⦄ → A\n"));
      (* An unnamed instance argument is a function type that Agda does not
         check. *)
      Test.assert_eq ~expected:(Ok [])
        (check (postulates ^ "postulate g : ⦃ Set ⦄ → A\n"));
      Test.assert_eq ~expected:(Ok [])
        (check
           (postulates ^ "postulate h : ⦃ x : A ⦄ {{ y : {z : A} → B }} → A\n")));
  it "should refuse typed instance binders outside function types" (fun () ->
      (match
         check
           ~options:
             "{-# OPTIONS -W ignore -WInstanceArgWithExplicitArg -Werror #-}\n"
           (postulates ^ "data D ⦃ x : A ⦄ : Set where\n")
       with
      | Error message ->
          require
            (String.starts_with ~prefix:"unsupported: --warning=error" message)
            message
      | Ok _ -> fail "accepted an unchecked instance parameter");
      match
        check
          ~options:
            "{-# OPTIONS -W ignore -WInstanceArgWithExplicitArg -Werror #-}\n"
          (postulates ^ "k : A → A\nk = λ {{x : A}} → x\n")
      with
      | Error message ->
          require
            (String.starts_with ~prefix:"unsupported: --warning=error" message)
            message
      | Ok _ -> fail "accepted an unchecked instance binder")

(* Editor rechecks restore checked imports. Every warm result must be the
   cold result of [Check.from_syntax] with the same loader and budget. *)
let () =
  describe "check editor imports" @@ fun it ->
  let modules = Hashtbl.create 8 in
  let define ?(library = Check.No_library) name text =
    Hashtbl.replace modules name (Source.of_string text, library)
  in
  let reset () =
    Hashtbl.reset modules;
    define "C" "module C where\ndata T : Set where\n  t : T\n";
    define "A" "module A where\nopen import C public\nid : T → T\nid x = x\n";
    define "B" "module B where\npostulate P : Set\n"
  in
  let load name =
    match Hashtbl.find_opt modules name with
    | Some (source, library) -> Check.Loaded (name ^ ".agda", source, library)
    | None -> Check.Missing
  in
  let rewinds = ref 0 in
  let speculate () =
    ( load,
      fun () ->
        incr rewinds;
        load )
  in
  let root ?(name = "Root") ?(options = "{-# OPTIONS --no-sized-types #-}\n")
      ?(imports = [ "A"; "B" ]) body =
    options ^ "module " ^ name ^ " where\n"
    ^ String.concat ""
        (List.map (fun name -> "open import " ^ name ^ "\n") imports)
    ^ body
  in
  let summarize = function
    | Ok checked ->
        Ok
          ( Check.declarations checked,
            Check.remaining_steps checked,
            List.map
              (fun (warning : Check.diagnostic) -> warning.message)
              (Check.warnings checked) )
    | Error (error : Check.diagnostic) ->
        Error (error.kind, error.file, error.start, error.message)
  in
  let compare ?library ?(max_steps = 100_000) ?(name = "Root") cache text =
    let syntax =
      Source.of_string text |> Check.scan |> Result.get_ok |> Check.parse
      |> Result.get_ok
    in
    let path = name ^ ".agda" in
    let cold =
      Check.from_syntax ?library ~max_steps ~navigate:ignore ~path ~load syntax
    in
    let warm =
      Check.from_syntax_editor ?library cache ~max_steps ~path ~load ~speculate
        syntax
    in
    let show = function
      | Ok (declarations, steps, warnings) ->
          Printf.sprintf "checked %d with %d steps left, warnings: %s"
            declarations steps
            (String.concat "; " warnings)
      | Error (_, _, start, message) ->
          Printf.sprintf "error at %d: %s" start message
    in
    Test.assert_eq ~show ~expected:(summarize cold) (summarize warm);
    summarize warm
  in
  let statistics = Check.editor_statistics in
  let use = "x : T\nx = id t\n" in
  it "should reuse a prefix only while its options and inputs match" (fun () ->
      reset ();
      rewinds := 0;
      let cache = Check.editor_imports () in
      require (Result.is_ok (compare cache (root use))) "the root failed";
      equal_int ~expected:1 (statistics cache).captures;
      equal_int ~expected:0 (statistics cache).hits;
      ignore (compare cache (root (use ^ "y : T\ny = x\n")));
      ignore (compare cache (root "x : T\nx = P\n"));
      equal_int ~expected:2 (statistics cache).hits;
      (* Comments and layout among the imports keep the prefix. *)
      ignore (compare cache ("-- Notes.\n" ^ root use ^ "\n"));
      ignore
        (compare cache
           ("{-# OPTIONS --no-sized-types #-}\n\
             module Root where\n\
             open import A -- first\n\n\
             open   import B\n" ^ use));
      equal_int ~expected:4 (statistics cache).hits;
      equal_int ~expected:1 (statistics cache).captures;
      (* A transitive input changes its bytes, then its library flags. *)
      define "C" "module C where\ndata T : Set where\n  t u : T\n";
      ignore (compare cache (root use));
      equal_int ~expected:1 (statistics cache).invalidations;
      equal_int ~expected:1 !rewinds;
      define
        ~library:(Check.Library { file = "c.agda-lib"; flags = [ "--safe" ] })
        "C" "module C where\ndata T : Set where\n  t u : T\n";
      ignore (compare cache (root use));
      equal_int ~expected:2 (statistics cache).invalidations;
      equal_int ~expected:3 (statistics cache).captures;
      (* The root's options and library select another prefix. *)
      ignore (compare cache (root ~options:"" use));
      ignore
        (compare
           ~library:(Check.Library { file = "r.agda-lib"; flags = [] })
           cache (root use));
      equal_int ~expected:5 (statistics cache).captures;
      equal_int ~expected:3 (statistics cache).prefixes;
      let hits = (statistics cache).hits in
      ignore (compare cache (root ~options:"" use));
      equal_int ~expected:(hits + 1) (statistics cache).hits;
      (* A budget below the recorded steps and a root that its imports
         reach are checked from scratch. *)
      require
        (Result.is_error (compare ~max_steps:8 cache (root use)))
        "a restored prefix escaped the step budget";
      ignore
        (compare ~name:"C" cache (root ~name:"C" ~imports:[ "A"; "B" ] use));
      equal_int ~expected:(hits + 1) (statistics cache).hits;
      equal_int ~expected:2 (statistics cache).invalidations);
  it "should keep no prefix whose imports fail or run out of steps" (fun () ->
      reset ();
      let cache = Check.editor_imports () in
      define "B" "module B where\npostulate P : Set\nbad : P\nbad = Set\n";
      require
        (Result.is_error (compare cache (root use)))
        "a failing import was accepted";
      define "B" "module B where\npostulate P : Set\n";
      require
        (Result.is_error (compare ~max_steps:8 cache (root use)))
        "an exhausted import was accepted";
      equal_int ~expected:0 (statistics cache).captures;
      equal_int ~expected:0 (statistics cache).prefixes;
      (* A root that fails after its imports keeps the completed prefix. *)
      ignore (compare cache (root "x : T\nx = P\n"));
      ignore (compare cache (root use));
      equal_int ~expected:1 (statistics cache).captures;
      equal_int ~expected:1 (statistics cache).hits);
  it "should restore a private copy of the imports for every check" (fun () ->
      reset ();
      let cache = Check.editor_imports () in
      (* Each root binds NATURAL to its own type. A binding left behind in
         the restored state would refuse the next one. *)
      let own name =
        root
          ("data " ^ name ^ " : Set where\n  zero : " ^ name ^ "\n  suc : "
         ^ name ^ " → " ^ name ^ "\n{-# BUILTIN NATURAL " ^ name
         ^ " #-}\nthree : " ^ name ^ "\nthree = 3\n")
      in
      List.iter
        (fun name -> require (Result.is_ok (compare cache (own name))) name)
        [ "M"; "N"; "M" ];
      equal_int ~expected:2 (statistics cache).hits;
      let retained = (statistics cache).retained_entries in
      ignore (compare cache (root use));
      equal_int ~expected:retained (statistics cache).retained_entries);
  it "should evict the least recently used prefix within its limits" (fun () ->
      reset ();
      let limits = { Check.default_editor_limits with max_prefixes = 2 } in
      let cache = Check.editor_imports ~limits () in
      let check imports = ignore (compare cache (root ~imports "")) in
      let expect ~hits ~captures ~evictions =
        equal_int ~expected:hits (statistics cache).hits;
        equal_int ~expected:captures (statistics cache).captures;
        equal_int ~expected:evictions (statistics cache).evictions
      in
      check [ "A" ];
      check [ "B" ];
      check [ "A" ];
      expect ~hits:1 ~captures:2 ~evictions:0;
      (* [B] is the least recently used. *)
      check [ "A"; "B" ];
      expect ~hits:1 ~captures:3 ~evictions:1;
      check [ "A" ];
      check [ "B" ];
      expect ~hits:2 ~captures:4 ~evictions:2;
      check [ "A" ];
      expect ~hits:3 ~captures:4 ~evictions:2;
      equal_int ~expected:2 (statistics cache).prefixes;
      (* A prefix larger than every limit together is not kept. *)
      let small =
        Check.editor_imports
          ~limits:{ Check.default_editor_limits with max_bytes = 16 }
          ()
      in
      ignore (compare small (root use));
      ignore (compare small (root use));
      equal_int ~expected:0 (statistics small).prefixes;
      equal_int ~expected:2 (statistics small).refusals;
      equal_int ~expected:0 (statistics small).hits)
