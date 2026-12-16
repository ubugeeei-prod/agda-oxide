module WordSelect = Word_select

let describe, require, equal_int, equal_string, fail =
  Test.(describe, require, equal_int, equal_string, fail)

let run () =
  describe "check" @@ fun it ->
  let check = Check_support_test.check in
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
        Check.remaining_steps (Result.get_ok (run Term.Reference input))
      in
      (* The least budget also covers each import's own check. *)
      let used =
        Check_budget_test.least_steps (fun max_steps ->
            run Term.Reference ~max_steps input)
      in
      let own = 100_000_000 - fuel in
      List.iter
        (fun mode ->
          let remaining text =
            Check.remaining_steps (Result.get_ok (run mode text))
          in
          equal_int ~expected:fuel (remaining (use "(count 1)" ^ live));
          equal_int ~expected:(used - own)
            (Check.remaining_steps
               (Result.get_ok (run mode ~max_steps:used input)));
          Test.assert_eq
            ~expected:
              (Result.get_error
                 (run Term.Reference ~max_steps:(used - 1) input))
            (Result.get_error (run mode ~max_steps:(used - 1) input));
          List.iter
            (fun bad ->
              let diagnostic = Result.get_error (run mode bad) in
              Test.assert_eq ~expected:Check.Typing diagnostic.kind)
            [ use "true"; "bad : 0 ≡ 0\nbad = apply family 1\n" ])
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);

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
      let reference = Result.get_ok (check Term.Reference "") in
      let projected = Result.get_ok (check Term.Projection "") in
      require (Check.projection_hits projected >= 2) "missing projected fields";
      let left = Check.remaining_steps reference in
      equal_int ~expected:left (Check.remaining_steps projected);
      let used = 100_000_000 - left in
      Test.assert_eq
        ~expected:
          (Result.get_error (check Term.Reference ~max_steps:(used - 1) ""))
        (Result.get_error (check Term.Projection ~max_steps:(used - 1) ""));
      let bad = "bad : pick (right 17 42) ≡ 17\nbad = refl\n" in
      Test.assert_eq
        ~expected:(Result.get_error (check Term.Reference bad))
        (Result.get_error (check Term.Projection bad)));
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
      let reference = Result.get_ok (run Term.Reference "") in
      let fuel = Check.remaining_steps reference in
      List.iter
        (fun mode ->
          let checked = Result.get_ok (run mode "") in
          equal_int ~expected:fuel (Check.remaining_steps checked);
          let hits, native = Check.eval_hits checked in
          require (hits >= 32) "family reductions did not reach the cache";
          require
            (native > 0
            = (mode = Term.Native
              && Option.is_some (WordSelect.compile ~if_false:0 ~if_true:1)))
            "unexpected native reduction count";
          Test.assert_eq
            ~expected:
              (Result.get_error (run Term.Reference "bad : F true\nbad = 42\n"))
            (Result.get_error (run mode "bad : F true\nbad = 42\n"));
          let steps = 100_000_000 - fuel - 1 in
          Test.assert_eq
            ~expected:
              (Result.get_error (run Term.Reference ~max_steps:steps ""))
            (Result.get_error (run mode ~max_steps:steps "")))
        [ Term.Cached; Term.Native ]);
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
          let reference = error Term.Reference in
          List.iter
            (fun mode -> Test.assert_eq ~expected:reference (error mode))
            [ Term.Cached; Term.Native ])
        [
          "bad : (b : Bool) → F b ≡ Nat\nbad b = refl\n";
          "opaque\n\
          \  G : Bool → Set\n\
          \  G false = Nat\n\
          \  G true = Bool\n\
           bad : G false ≡ Nat\n\
           bad = refl\n";
        ]);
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
        ))

let () =
  run ();
  Check_fixtures_test.run ();
  Check_request_test.run ();
  Check_imports_test.run ();
  Check_cache_test.run ();
  Check_literate_test.run ();
  Check_warnings_test.run ();
  Check_editor_test.run ();
  Check_budget_test.run ()
