let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

let () =
  describe "nat_erased" @@ fun it ->
  let check body =
    let source =
      Source.of_string
        ("module sample where\n\
          import Agda.Builtin.Nat as N\n\
          open import Agda.Builtin.Bool using (Bool; true; false)\n" ^ body)
    in
    match Check.run ~path:"sample.agda" source with
    | Ok checked -> (checked, Check.Hir.global_count checked - 1)
    | Error diagnostic -> fail diagnostic.message
  in
  let front_end = Nat_erased.front_end in
  let prepare ?arena native body =
    let checked, entry = check body in
    Nat_jit.prepare ~front_end ~native ?arena checked ~entry
  in
  (* Run the plan in both evaluators. *)
  let show = function
    | Ok n -> string_of_int n
    | Error
        ( Scalar.Unsupported_entry reason
        | Scalar.Limit reason
        | Scalar.Backend_error reason ) ->
        reason
  in
  let agree ?arena body inputs expected =
    let checked, entry = check body in
    List.iter
      (fun native ->
        let erased =
          match Nat_jit.prepare ~front_end ~native ?arena checked ~entry with
          | Ok code -> code
          | Error error ->
              fail
                (match error with
                | Scalar.Unsupported_entry reason
                | Limit reason
                | Backend_error reason ->
                    reason)
        in
        List.iter2
          (fun input expected ->
            assert_eq ~show ~expected (Nat_jit.call erased input))
          inputs expected)
      [ false; true ]
  in
  let refused body fragment =
    match prepare true body with
    | Ok _ -> fail "expected a refusal"
    | Error (Scalar.Unsupported_entry reason) ->
        require (Test.contains reason fragment) reason
    | Error _ -> fail "expected an unsupported entry"
  in
  let main expr = "main : N.Nat → N.Nat\nmain x = " ^ expr ^ "\n" in
  let exhausted = Error (Scalar.Limit "natural recursion budget exhausted") in
  it "should lower straight code with helpers and checked arithmetic" (fun () ->
      agree
        ("affine : N.Nat → N.Nat → N.Nat\naffine a b = N._+_ (N._*_ a 3) b\n"
        ^ main "N.suc (N._-_ (affine x 5) 20)")
        [ 0; 5; 10; max_int ]
        [ Ok 1; Ok 1; Ok 16; Error Scalar.out_of_range ]);
  it "should return a Boolean word from a Nat → Bool entry" (fun () ->
      agree "main : N.Nat → Bool\nmain x = N._<_ x 10\n" [ 9; 10 ]
        [ Ok 1; Ok 0 ]);
  it "should run a self tail loop and spend the shared step budget" (fun () ->
      let body =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N._+_ acc 2) n\n"
        ^ main "N.suc (count 0 x)"
      in
      agree body [ 0; 3; 4096; 4097 ] [ Ok 1; Ok 7; Ok 8193; exhausted ]);
  it "should loop on the entry itself" (fun () ->
      agree "main : N.Nat → N.Nat\nmain N.zero = 5\nmain (N.suc n) = main n\n"
        [ 0; 9; 4096; 4097 ]
        [ Ok 5; Ok 5; Ok 5; exhausted ]);
  it "should resume after sequential loops and skip a loop in another arm"
    (fun () ->
      let body =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N.suc acc) n\n\
         main : N.Nat → N.Nat\n\
         main N.zero = 7\n\
         main (N.suc n) = N._+_ (count 0 n) (count 100 n)\n"
      in
      agree body [ 0; 1; 3 ] [ Ok 7; Ok 100; Ok 104 ];
      (* Only the selected arm's loop spends the budget. *)
      agree
        ("count : N.Nat → N.Nat → N.Nat\n\
          count acc N.zero = acc\n\
          count acc (N.suc n) = count (N.suc acc) n\n"
       ^ "pick : Bool → N.Nat → N.Nat\n\
          pick false n = count 0 n\n\
          pick true n = 1\n"
        ^ main "pick (N._<_ x 4000) x")
        [ 3; 4096; 4097 ]
        [ Ok 1; Ok 4096; exhausted ]);
  it "should carry records through loop state and return one" (fun () ->
      let body =
        "record Pair : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : N.Nat\n\
        \    snd : N.Nat\n\
         open Pair\n\
         fibs : Pair → N.Nat → Pair\n\
         fibs p N.zero = p\n\
         fibs (a , b) (N.suc n) = fibs (b , N._+_ a b) n\n"
        ^ main "N._+_ (fst (fibs (0 , 1) x)) (snd (fibs (0 , 1) 0))"
      in
      (* The last step also computes fib (n + 1), which overflows at 90. *)
      agree body [ 0; 1; 10; 89; 90 ]
        [ Ok 1; Ok 2; Ok 56; Ok 1779979416004714190; Error Scalar.out_of_range ]);
  it "should return the old fields together from a record fold" (fun () ->
      let body =
        {|record Pair : Set where
  constructor mk
  field left right : N.Nat

walk : N.Nat → Pair
walk N.zero = mk 0 1
walk (N.suc k) = mk (Pair.right (walk k)) (N.suc (Pair.left (walk k)))

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 4096 (Pair.left p)) (Pair.right p)
|}
        ^ main "encode (walk x)"
      in
      agree body
        [ 0; 1; 2; 4095; 4096; 4097; 0 ]
        [ Ok 1; Ok 4097; Ok 4098; Ok 8390656; Ok 8390657; exhausted; Ok 1 ]);
  it "should count all words in a record fold before reserving state" (fun () ->
      let program width =
        let words f = String.concat " " (List.init width f) in
        let field i = "w" ^ string_of_int i in
        let read i =
          "(N.suc (State." ^ field ((i + 1) mod width) ^ " (go k)))"
        in
        Printf.sprintf
          {|record State : Set where
  constructor mk
  field %s : N.Nat

go : N.Nat → State
go N.zero = mk %s
go (N.suc k) = mk %s
|}
          (words field) (words string_of_int) (words read)
        ^ main "State.w0 (go x)"
      in
      agree (program 8) [ 0; 1; 7; 8; 4096; 4097 ]
        [ Ok 0; Ok 2; Ok 14; Ok 8; Ok 4096; exhausted ];
      refused (program 9) "at most eight fold result words");
  it "should allocate and read arena cells in loops" (fun () ->
      let body =
        "data List : Set where\n\
        \  [] : List\n\
        \  _∷_ : N.Nat → List → List\n\
         build : List → N.Nat → List\n\
         build acc N.zero = acc\n\
         build acc (N.suc n) = build (n ∷ acc) n\n\
         total : N.Nat → List → N.Nat\n\
         total acc [] = acc\n\
         total acc (x ∷ xs) = total (N._+_ acc x) xs\n"
        ^ main "total 0 (build [] x)"
      in
      agree body [ 0; 1; 30; 100 ] [ Ok 0; Ok 0; Ok 435; Ok 4950 ];
      agree ~arena:1024 body [ 30; 100 ]
        [ Ok 435; Error (Scalar.Limit "natural arena exhausted") ]);
  it
    "should keep the first failure across consecutive arithmetic and allocation"
    (fun () ->
      let declarations =
        {|data Box : Set where
  box : N.Nat → Box

before : N.Nat → Box → N.Nat
before n (box m) = N._+_ n m

after : Box → N.Nat → N.Nat
after (box m) n = N._+_ m n
|}
      in
      let overflow = Error Scalar.out_of_range in
      let exhausted = Error (Scalar.Limit "natural arena exhausted") in
      let before = declarations ^ main "before (N.suc x) (box x)" in
      agree ~arena:16 before [ 0; max_int ] [ exhausted; overflow ];
      agree ~arena:32 before [ max_int; 0 ] [ overflow; Ok 1 ];
      agree ~arena:16
        (declarations ^ main "after (box x) (N.suc x)")
        [ 0; max_int ] [ exhausted; exhausted ];
      let loops =
        declarations
        ^ {|walk : N.Nat → N.Nat → N.Nat
walk a N.zero = a
walk a (N.suc k) = walk (before a (box 1)) k

pick : Bool → N.Nat → N.Nat
pick true a = walk a 1
pick false a = a
|}
      in
      agree ~arena:16
        (loops ^ main "walk (N.suc x) 1")
        [ 0; max_int ] [ exhausted; overflow ];
      agree ~arena:16
        (loops ^ main "pick (N._<_ 0 x) (N.suc x)")
        [ 0; 1; max_int ]
        [ Ok 1; exhausted; overflow ]);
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
  it "should fold a primitive recursion with unchanged parameters" (fun () ->
      (* One seed, then one step per predecessor, reading the previous
         answer wherever the definition calls itself. *)
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc k) = N._*_ (N.suc k) (main k)\n"
        [ 0; 5; 20; 21 ]
        [ Ok 1; Ok 120; Ok 2432902008176640000; Error Scalar.out_of_range ];
      let pow =
        "pow : N.Nat → N.Nat → N.Nat\n\
         pow b N.zero = 1\n\
         pow b (N.suc k) = N._*_ b (pow b k)\n"
      in
      agree
        (pow ^ main "pow 3 x")
        [ 0; 4; 39; 40 ]
        [ Ok 1; Ok 81; Ok 4052555153018976267; Error Scalar.out_of_range ];
      (* A fold in an untaken arm spends no fuel, and a Boolean split in the
         step selects per iteration. *)
      agree
        (pow
       ^ "parity : Bool → N.Nat → N.Nat\n\
          parity b N.zero = 0\n\
          parity true (N.suc k) = N.suc (parity true k)\n\
          parity false (N.suc k) = N._*_ 2 (parity false k)\n\
          pick : Bool → N.Nat → N.Nat\n\
          pick true n = pow 2 n\n\
          pick false n = parity true n\n" ^ main "pick (N._<_ x 10) x")
        [ 3; 10; 4096; 4097 ]
        [ Ok 8; Ok 10; Ok 4096; exhausted ]);
  it "should fold a recursion whose parameters move by fixed strides" (fun () ->
      (* The loop recovers each parameter from the terminal value of an
         increase, or from the original value of a decrease, which
         saturates at zero. *)
      let series =
        "series : N.Nat → N.Nat → N.Nat → N.Nat\n\
         series a d N.zero = a\n\
         series a d (N.suc k) = N._+_ a (series (N._+_ a d) d k)\n\
         down : N.Nat → N.Nat → N.Nat\n\
         down a N.zero = a\n\
         down a (N.suc k) = N._+_ a (down (N._-_ a 3) k)\n"
      in
      agree
        (series ^ main "series 2 x x")
        [ 0; 1; 3; 4096; 4097 ]
        [ Ok 2; Ok 5; Ok 26; Ok 34368135170; exhausted ];
      agree
        (series ^ main "down 10 x")
        [ 0; 2; 5; 100 ]
        [ Ok 10; Ok 21; Ok 22; Ok 22 ];
      (* The terminal sum is checked before the seed. *)
      agree
        (series ^ main "series 4611686018427387900 2 x")
        [ 1; 2 ]
        [ Error Scalar.out_of_range; Error Scalar.out_of_range ]);
  it "should fold a recursion with seeds for zero and one" (fun () ->
      (* Reading both answers carries both. Reading only the older one
         steps by two from the seed the parity selects. Reading only the
         recent one starts from the seed for one. *)
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc N.zero) = 1\n\
         main (N.suc (N.suc n)) = N._+_ (main (N.suc n)) (main n)\n"
        [ 0; 1; 10; 90; 91 ]
        [ Ok 0; Ok 1; Ok 55; Ok 2880067194370816120; Error Scalar.out_of_range ];
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc N.zero) = 7\n\
         main (N.suc (N.suc n)) = N.suc (main n)\n"
        [ 0; 1; 8; 9; 8193; 8194 ]
        [ Ok 0; Ok 7; Ok 4; Ok 11; Ok 4103; exhausted ];
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = N.suc 4611686018427387903\n\
         main (N.suc N.zero) = 3\n\
         main (N.suc (N.suc n)) = N.suc (main (N.suc n))\n"
        [ 0; 1; 5; 4097; 4098 ]
        [ Error Scalar.out_of_range; Ok 3; Ok 7; Ok 4099; exhausted ]);
  it "should divide with the checked helpers" (fun () ->
      agree
        (main "N._+_ (N.div-helper 0 6 x 6) (N.mod-helper 0 6 x 6)")
        [ 0; 20; 48 ] [ Ok 0; Ok 8; Ok 12 ]);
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
  it "should share the visit budget across inlined definitions" (fun () ->
      let aliases n =
        "a0 : N.Nat\na0 = 0\n"
        ^ String.concat ""
            (List.init n (fun i ->
                 Printf.sprintf "a%d : N.Nat\na%d = a%d\n" (i + 1) (i + 1) i))
        ^ main ("a" ^ string_of_int n)
      in
      require (Result.is_ok (prepare true (aliases 254))) "refused 254 aliases";
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Result.map ignore (prepare true (aliases 255))));
  it "should refuse an entry that is not unary" (fun () ->
      let checked, entry =
        check "data T : Set where\n  t : T\nmain : N.Nat → T\nmain _ = t\n"
      in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry
                "expected an explicit Nat → Nat or Nat → Bool entry"))
        (Result.map ignore (Nat_jit.prepare ~front_end checked ~entry)));
  it "should emit a verified object for an accepted plan" (fun () ->
      let checked, entry =
        check
          ("count : N.Nat → N.Nat → N.Nat\n\
            count acc N.zero = acc\n\
            count acc (N.suc n) = count (N.suc acc) n\n" ^ main "count 1 x")
      in
      require
        (Result.is_ok
           (Nat_jit.object_code ~front_end ~max_bytes:max_int checked ~entry))
        "object";
      require
        (Result.is_ok
           (Nat_jit.dump ~front_end ~max_bytes:max_int checked ~entry))
        "dump";
      assert_eq ~expected:(Ok false)
        (Nat_jit.uses_arena ~front_end checked ~entry))
