module Support = Nat_erased_support_test
module NatJit = Nat_jit

let describe, assert_eq, require = Test.(describe, assert_eq, require)

let run () =
  describe "nat_erased" @@ fun it ->
  let check, front_end, agree, refused, main, exhausted =
    Support.(check, front_end, agree, refused, main, exhausted)
  in
  it "should lower straight code with helpers and checked arithmetic" (fun () ->
      agree
        ("affine : N.Nat → N.Nat → N.Nat\naffine a b = N._+_ (N._*_ a 3) b\n"
        ^ main "N.suc (N._-_ (affine x 5) 20)")
        [ 0; 5; 10; max_int ]
        [ Ok 1; Ok 1; Ok 16; Error Scalar.out_of_range ]);
  it "should return a Boolean word from a Nat → Bool entry" (fun () ->
      agree "main : N.Nat → Bool\nmain x = N._<_ x 10\n" [ 9; 10 ]
        [ Ok 1; Ok 0 ]);
  it "should evaluate both branches of a selector, as a strict call" (fun () ->
      let body =
        "if_then_else_ : {A : Set} → Bool → A → A → A\n\
         if true then x else _ = x\n\
         if false then _ else y = y\n"
        ^ main "if N._<_ x 4294967296 then N._*_ x x else x"
      in
      agree body
        [ 3; (1 lsl 31) - 1; 1 lsl 33 ]
        [
          Ok 9;
          Ok (((1 lsl 31) - 1) * ((1 lsl 31) - 1));
          Error Scalar.out_of_range;
        ]);
  it "should report the first failure in a selector's argument order" (fun () ->
      (* All three parts run, in the order the selector takes them, as in
         a strict call, so the first failure is reported.
         [pick] takes its true branch first, [flip] its false branch, and
         [last] takes its condition after both branches. *)
      let selectors =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N.suc acc) n\n\
         data List : Set where\n\
        \  [] : List\n\
        \  _∷_ : N.Nat → List → List\n\
         build : List → N.Nat → List\n\
         build acc N.zero = acc\n\
         build acc (N.suc n) = build (n ∷ acc) n\n\
         size : N.Nat → List → N.Nat\n\
         size acc [] = acc\n\
         size acc (_ ∷ xs) = size (N.suc acc) xs\n\
         pick : Bool → N.Nat → N.Nat → N.Nat\n\
         pick true a b = a\n\
         pick false a b = b\n\
         flip : Bool → N.Nat → N.Nat → N.Nat\n\
         flip false a b = a\n\
         flip true a b = b\n\
         last : N.Nat → N.Nat → Bool → N.Nat\n\
         last a b true = a\n\
         last a b false = b\n"
      in
      let overflow = Error Scalar.out_of_range in
      let failures =
        [
          ("N._*_ x x", overflow);
          ("count 0 x", exhausted);
          ("size 0 (build [] x)", Error (Scalar.Limit "natural arena exhausted"));
        ]
      in
      let x = 1 lsl 32 in
      let first_failure call expected =
        agree ~arena:1024 (selectors ^ main call) [ x ] [ expected ]
      in
      List.iter
        (fun (first, error) ->
          List.iter
            (fun (second, _) ->
              if first <> second then (
                first_failure
                  (Printf.sprintf "pick (N._<_ x 1) (%s) (%s)" first second)
                  error;
                first_failure
                  (Printf.sprintf "flip (N._<_ 1 x) (%s) (%s)" first second)
                  error;
                first_failure
                  (Printf.sprintf "last (%s) (%s) (N._<_ x 1)" first second)
                  error))
            failures;
          (* A failing condition comes after both branches of [last]. *)
          first_failure
            (Printf.sprintf "pick (N._<_ (N._*_ x x) 1) (%s) 0" first)
            overflow;
          first_failure
            (Printf.sprintf "last (%s) 0 (N._<_ (N._*_ x x) 1)" first)
            error)
        failures);
  it "should refuse what native code does not support, by name" (fun () ->
      let choose =
        "choose : Bool → N.Nat → N.Nat\nchoose true _ = 1\nchoose false y = y\n"
      in
      refused
        ("data List : Set where\n\
         \  [] : List\n\
         \  _∷_ : N.Nat → List → List\n\
          length : List → N.Nat\n\
          length [] = 0\n\
          length (_ ∷ xs) = N.suc (length xs)\n" ^ main "length (x ∷ [])")
        "sample.length recurses without a split on a natural parameter";
      refused
        ("apply : (N.Nat → N.Nat) → N.Nat → N.Nat\napply f y = f y\n"
        ^ main "apply (λ y → N.suc y) x")
        "not lowered to native code";
      refused
        ("open import Agda.Builtin.String using (primStringEquality)\n" ^ choose
        ^ main "choose (primStringEquality \"a\" \"b\") x")
        "strings";
      refused
        ("open import Agda.Builtin.Char using (primCharToNat)\n"
        ^ main "N._+_ x (primCharToNat 'a')")
        "characters";
      refused
        ("open import Agda.Builtin.Float using (primFloatEquality)\n" ^ choose
        ^ main "choose (primFloatEquality 1.0 2.0) x")
        "floats");
  it "should refuse an entry that is not unary" (fun () ->
      let checked, entry =
        check "data T : Set where\n  t : T\nmain : N.Nat → T\nmain _ = t\n"
      in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry
                "expected an explicit Nat → Nat or Nat → Bool entry"))
        (Result.map ignore (NatJit.prepare ~front_end checked ~entry)));
  it "should emit a verified object for an accepted plan" (fun () ->
      let checked, entry =
        check
          ("count : N.Nat → N.Nat → N.Nat\n\
            count acc N.zero = acc\n\
            count acc (N.suc n) = count (N.suc acc) n\n" ^ main "count 1 x")
      in
      require
        (Result.is_ok
           (NatJit.object_code ~front_end ~max_bytes:max_int checked ~entry))
        "object";
      require
        (Result.is_ok
           (NatJit.dump ~front_end ~max_bytes:max_int checked ~entry))
        "dump";
      assert_eq ~expected:(Ok false)
        (NatJit.uses_arena ~front_end checked ~entry))

let () =
  run ();
  Nat_erased_loop_test.run ();
  Nat_erased_state_test.run ();
  Nat_erased_calls_test.run ();
  Nat_erased_strides_test.run ()
