let describe, assert_eq = Test.(describe, assert_eq)

module Nat_jit = Nat_jit_support_test.Nat_jit

let run () =
  describe "natural folds" @@ fun it ->
  let prepare, main, both, count, exhausted =
    Nat_jit_support_test.(prepare, main, both, count, exhausted)
  in
  it "should retain earlier operands and the input across a fold" (fun () ->
      let source =
        count
        ^ "choose : N.Nat → N.Nat → N.Nat\n\
           choose N.zero y = N._-_ 10 y\n\
           choose (N.suc k) y = N._+_ k y\n"
        ^ main "N._+_ (N._*_ x x) (choose (count x) (N.suc x))"
      in
      both source (fun code ->
          assert_eq
            ~expected:(Ok [| 9; 15; 16785408; 3; 9 |])
            (Nat_jit.batch code [| 0; 3; 4096; 1; 0 |]);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int)));
  it "should resume through unconditional helper calls" (fun () ->
      let wrappers =
        count
        ^ "offset : N.Nat → N.Nat → N.Nat\n\
           offset a b = N._+_ a (count b)\n\
           twice : N.Nat → N.Nat\n\
           twice n = N._*_ 2 (offset (N.suc n) n)\n"
      in
      both
        (wrappers ^ main "N._+_ (N._*_ x x) (twice x)")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 2; 23; 16793602; 7 |])
            (Nat_jit.batch code [| 0; 3; 4096; 1 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4097));
      both (wrappers ^ "main : N.Nat → N.Nat\nmain = offset 7\n") (fun code ->
          assert_eq ~expected:(Ok 10) (Nat_jit.call code 3);
          assert_eq ~expected:(Ok 7) (Nat_jit.call code 0)));
  it "should only resume a successful recurrence" (fun () ->
      let exhausted =
        Error (Scalar.Limit "natural recursion budget exhausted")
      in
      both
        ("down : N.Nat → N.Nat\ndown N.zero = 0\ndown (N.suc n) = down n\n"
       ^ main "N.suc (down x)")
        (fun code ->
          assert_eq ~expected:(Ok 1) (Nat_jit.call code 4096);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097));
      let limit = string_of_int max_int in
      both
        (count ^ main ("N._+_ (count x) " ^ limit))
        (fun code ->
          assert_eq ~expected:(Ok max_int) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097));
      both
        (count ^ "discard : N.Nat → N.Nat\ndiscard _ = 12\n"
       ^ main "discard (count x)")
        (fun code ->
          assert_eq ~expected:(Ok 12) (Nat_jit.call code 4096);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097));
      both
        ("twice : N.Nat → N.Nat\n\
          twice N.zero = 1\n\
          twice (N.suc k) = N._*_ 2 (twice k)\n" ^ main "N._*_ (twice x) 0")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.batch code [| 61; 62 |])));
  it "should share the input budget across repeated and nested calls" (fun () ->
      let limit = Error (Scalar.Limit "natural recursion budget exhausted") in
      let twice =
        count ^ "wrapped : N.Nat → N.Nat\nwrapped n = count n\n"
        ^ main "N._+_ (wrapped x) (wrapped x)"
      in
      both twice (fun code ->
          assert_eq
            ~expected:(Ok [| 4096; 0; 4096 |])
            (Nat_jit.batch code [| 2048; 0; 2048 |]);
          assert_eq ~expected:limit (Nat_jit.call code 2049));
      both
        (count ^ main "count (count x)")
        (fun code ->
          assert_eq ~expected:(Ok 2048) (Nat_jit.call code 2048);
          assert_eq ~expected:limit (Nat_jit.call code 2049));
      both
        (count ^ main "N._+_ (count x) (count 1)")
        (fun code ->
          assert_eq ~expected:(Ok 4096) (Nat_jit.call code 4095);
          assert_eq ~expected:limit (Nat_jit.call code 4096)));
  it
    "should thread a result into another loop's seed and preserve earlier \
     values" (fun () ->
      let source =
        count
        ^ "add : N.Nat → N.Nat → N.Nat\n\
           add a N.zero = N.suc a\n\
           add a (N.suc n) = N.suc (add a n)\n"
        ^ main "N._+_ (N._*_ x x) (add (N.suc (count x)) (count x))"
      in
      both source (fun code ->
          assert_eq
            ~expected:(Ok [| 2; 17; 1865957; 5 |])
            (Nat_jit.batch code [| 0; 3; 1365; 1 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 1366)));
  it "should stop before later loops and preserve the first failure" (fun () ->
      let huge = string_of_int max_int in
      let overflow = "count (N.suc " ^ huge ^ ")" in
      let source x y = count ^ main ("N._+_ (" ^ x ^ ") (" ^ y ^ ")") in
      both (source "count x" overflow) (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 4096);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4097));
      both (source overflow "count x") (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 4097)));
  it "should bound the number of loops separately from the runtime budget"
    (fun () ->
      let rec nest n = if n = 0 then "x" else "count (" ^ nest (n - 1) ^ ")" in
      both
        (count ^ main (nest 8))
        (fun code ->
          assert_eq ~expected:(Ok 512) (Nat_jit.call code 512);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 513));
      assert_eq
        ~expected:
          (Error (Scalar.Limit "expected at most 8 recursive helper calls"))
        (prepare true (count ^ main (nest 9))));
  it "should keep a conditional call separate from an unconditional one"
    (fun () ->
      let source arm =
        count ^ "outer : N.Nat → N.Nat\nouter N.zero = " ^ arm
        ^ "\nouter (N.suc n) = n\n"
      in
      List.iter
        (fun expr ->
          both
            (source "7" ^ main expr)
            (fun code ->
              assert_eq
                ~expected:(Ok [| 7; 5 |])
                (Nat_jit.batch code [| 0; 3 |]));
          both
            (source "count 4097" ^ main expr)
            (fun code ->
              assert_eq
                ~expected:
                  (Error (Scalar.Limit "natural recursion budget exhausted"))
                (Nat_jit.call code 0);
              assert_eq ~expected:(Ok 8191) (Nat_jit.call code 4096)))
        [ "N._+_ (outer x) (count x)"; "N._+_ (count x) (outer x)" ]);
  it "should resume only the selected entry branch after repeated splits"
    (fun () ->
      both
        (count
       ^ "wrapped : N.Nat → N.Nat\n\
          wrapped n = count n\n\
          main : N.Nat → N.Nat\n\
          main N.zero = wrapped 4096\n\
          main (N.suc N.zero) = count 4097\n\
          main (N.suc (N.suc n)) = N._+_ (count n) (count (N.suc n))\n")
        (fun code ->
          let inputs = [| 2; 3; 0; 2049; 0; 2 |] in
          let expected = Ok [| 1; 3; 4096; 4095; 4096; 1 |] in
          assert_eq ~expected (Nat_jit.batch code inputs);
          List.iter
            (fun x ->
              assert_eq
                ~expected:
                  (Error (Scalar.Limit "natural recursion budget exhausted"))
                (Nat_jit.batch code [| 2; x; 0 |]))
            [ 1; 2050 ];
          assert_eq ~expected (Nat_jit.batch code inputs)));
  it "should preserve prefix failures and suppress inactive arithmetic"
    (fun () ->
      let huge = string_of_int max_int in
      let seed =
        "add : N.Nat → N.Nat → N.Nat\n\
         add a N.zero = N.suc a\n\
         add a (N.suc n) = N.suc (add a n)\n"
      in
      let choose arm =
        count ^ seed ^ "pick : N.Nat → N.Nat\npick N.zero = " ^ arm
        ^ "\npick (N.suc n) = count n\n"
      in
      List.iter
        (fun arm ->
          both
            (choose arm ^ main "pick (count x)")
            (fun code ->
              assert_eq
                ~expected:(Ok [| 1; 2047; 0 |])
                (Nat_jit.batch code [| 2; 2048; 1 |]);
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code 0)))
        [ "count (N.suc " ^ huge ^ ")"; "add " ^ huge ^ " 0"; "N.suc " ^ huge ];
      both
        (choose "count 4097" ^ main ("N._+_ (N.suc " ^ huge ^ ") (pick x)"))
        (fun code ->
          List.iter
            (fun x ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code x))
            [ 0; 1 ]));
  it "should mask an inactive tail loop with a failing base case" (fun () ->
      let source =
        "step : N.Nat → N.Nat → N.Nat\n\
         step a N.zero = N.suc a\n\
         step a (N.suc n) = step (N.suc a) n\n\
         main : N.Nat → N.Nat\n\
         main N.zero = 8\n\
         main (N.suc k) = step " ^ string_of_int max_int ^ " k\n"
      in
      both source (fun code ->
          List.iter
            (fun x ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code x))
            [ 1; 2 ];
          assert_eq ~expected:(Ok 8) (Nat_jit.call code 0)));
  it "should charge unselected calls to the static limit" (fun () ->
      let rec nest n = if n = 0 then "0" else "count (" ^ nest (n - 1) ^ ")" in
      let pick n =
        count ^ "pick : N.Nat → N.Nat\npick N.zero = " ^ nest n
        ^ "\npick (N.suc k) = count k\n" ^ main "pick 1"
      in
      both (pick 7) (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 5));
      assert_eq
        ~expected:
          (Error (Scalar.Limit "expected at most 8 recursive helper calls"))
        (prepare true (pick 8)));
  it "should finish a recursive seed before starting a direct fold" (fun () ->
      both
        (count
       ^ "main : N.Nat → N.Nat\n\
          main N.zero = count 1\n\
          main (N.suc n) = N.suc (main n)\n") (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 4096; 6 |])
            (Nat_jit.batch code [| 0; 4095; 5 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4096)));
  it "should pass a fixed parameter through nested seeds and resume the caller"
    (fun () ->
      both
        (count
       ^ "inner : N.Nat → N.Nat → N.Nat\n\
          inner a N.zero = count a\n\
          inner a (N.suc n) = N.suc (inner a n)\n\
          outer : N.Nat → N.Nat → N.Nat\n\
          outer a N.zero = N._+_ (inner a 2) (count 1)\n\
          outer a (N.suc n) = N.suc (outer a n)\n"
        ^ main "N._+_ (outer (count x) 3) (count 2)")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 8; 9; 2052 |])
            (Nat_jit.batch code [| 0; 1; 2044 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 2045)));
  it "should guard every level of a conditional seed" (fun () ->
      let huge = string_of_int max_int in
      let body =
        count ^ "initial : N.Nat → N.Nat\ninitial N.zero = count (N.suc " ^ huge
        ^ ")\n\
           initial (N.suc n) = count n\n\
           outer : N.Nat → N.Nat → N.Nat\n\
           outer a N.zero = initial a\n\
           outer a (N.suc n) = N.suc (outer a n)\n\
           main : N.Nat → N.Nat\n\
           main N.zero = 17\n\
           main (N.suc n) = outer n 1\n"
      in
      both body (fun code ->
          assert_eq
            ~expected:(Ok [| 17; 1; 4096; 17 |])
            (Nat_jit.batch code [| 0; 2; 4097; 0 |]);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4098)));
  it "should count the seed and its consumer against the same loop limit"
    (fun () ->
      let rec nest n = if n = 0 then "1" else "count (" ^ nest (n - 1) ^ ")" in
      let source n =
        count ^ "outer : N.Nat → N.Nat\nouter N.zero = " ^ nest n
        ^ "\nouter (N.suc n) = N.suc (outer n)\n" ^ main "outer x"
      in
      both (source 7) (fun code ->
          assert_eq ~expected:(Ok 4090) (Nat_jit.call code 4089));
      assert_eq
        ~expected:
          (Error (Scalar.Limit "expected at most 8 recursive helper calls"))
        (prepare true (source 8)));
  it "should pass each previous answer to a fresh helper" (fun () ->
      both
        (count
       ^ {|outer : N.Nat → N.Nat
outer N.zero = 1
outer (N.suc n) = count (outer n)
|}
       ^ main "outer x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 1; 1 |])
            (Nat_jit.batch code [| 2048; 0; 2048 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 2049)));
  it "should carry the final inner budget to the next outer call" (fun () ->
      both
        (count
       ^ {|acc : N.Nat → N.Nat → N.Nat
acc a N.zero = count a
acc a (N.suc k) = acc (N._+_ a (count 1)) k
outer : N.Nat → N.Nat
outer N.zero = 0
outer (N.suc n) = N._+_ (acc 0 2) (outer n)
|}
        ^ main "N._+_ (outer x) (count 1)")
        (fun code ->
          (* Two tail calls, two inner increments, two final count
             steps and one outer step per iteration, then one more. *)
          assert_eq
            ~expected:(Ok [| 1; 1171; 5 |])
            (Nat_jit.batch code [| 0; 585; 2 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 586)));
  it "should skip calls in an inactive outer loop and its last iteration"
    (fun () ->
      both
        (count
       ^ {|outer : N.Nat → N.Nat
outer N.zero = 3
outer (N.suc n) = N._+_ (count 4095) (outer n)
main : N.Nat → N.Nat
main N.zero = 17
main (N.suc n) = outer n
|}
        ) (fun code ->
          assert_eq
            ~expected:(Ok [| 17; 3; 4098; 17 |])
            (Nat_jit.batch code [| 0; 1; 2; 0 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 3)));
  it "should leave the full budget for the selected arm after a skipped fold"
    (fun () ->
      let source =
        count
        ^ {|fold : N.Nat → N.Nat
fold N.zero = 0
fold (N.suc k) = N._+_ (count 1) (fold k)
main : N.Nat → N.Nat
main N.zero = fold 2048
main (N.suc k) = count k
|}
      in
      both source (fun code ->
          assert_eq
            ~expected:(Ok [| 4096; 2048; 0; 4096 |])
            (Nat_jit.batch code [| 4097; 0; 1; 4097 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4098)));
  it "should stop at the first failed call inside a successor" (fun () ->
      let body first second =
        count
        ^ "main : N.Nat → N.Nat\n\
           main N.zero = 9\n\
           main (N.suc n) = N._+_ (main n) (N._+_ (" ^ first ^ ") (" ^ second
        ^ "))\n"
      in
      let overflow = "count (N.suc " ^ string_of_int max_int ^ ")" in
      let long = "count 4097" in
      both (body long overflow) (fun code ->
          assert_eq ~expected:(Ok 9) (Nat_jit.call code 0);
          assert_eq ~expected:exhausted (Nat_jit.call code 1));
      both (body overflow long) (fun code ->
          assert_eq ~expected:(Ok 9) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1)));
  it "should keep the two predecessor answers in order with fixed parameters"
    (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat
series a N.zero b = a
series a (N.suc N.zero) b = b
series a (N.suc j@(N.suc k)) b =
  N._+_ (series a k b) (N._*_ 2 (series a j b))
|}
       ^ main "series 2 x 5")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 70; 2; 5; 12; 29; 70 |])
            (Nat_jit.batch code [| 4; 0; 1; 2; 3; 4 |])));
  it "should charge one backedge per answer after the first two" (fun () ->
      both
        {|main : N.Nat → N.Nat
main N.zero = 0
main (N.suc N.zero) = 1
main (N.suc (N.suc k)) = N.suc (N._-_ (main (N.suc k)) (main k))
|}
        (fun code ->
          assert_eq ~expected:(Ok 1) (Nat_jit.call code 4097);
          assert_eq ~expected:exhausted (Nat_jit.call code 4098);
          assert_eq ~expected:(Ok 2) (Nat_jit.call code 3)));
  it "should start a two-step recurrence at the input parity" (fun () ->
      both
        {|main : N.Nat → N.Nat
main N.zero = 3
main (N.suc N.zero) = 7
main (N.suc (N.suc k)) = N.suc (main k)
|}
        (fun code ->
          assert_eq
            ~expected:(Ok [| 3; 7; 4; 8; 4099; 4103 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 8192; 8193 |]);
          List.iter
            (fun n -> assert_eq ~expected:exhausted (Nat_jit.call code n))
            [ 8194; 8195; max_int - 1; max_int ]));
  it "should keep the adjacent indices and fixed arguments in each step"
    (fun () ->
      let source input =
        {|fold : N.Nat → N.Nat → N.Nat → N.Nat
fold a N.zero b = a
fold a (N.suc N.zero) b = b
fold a n@(N.suc j@(N.suc k)) b =
  N._+_ (N._*_ n (N._+_ j a)) (N._+_ b (fold a |}
        ^ input ^ " b))\n" ^ main "fold 11 x 2"
      in
      List.iter
        (fun (arg, delta) ->
          both (source arg) (fun code ->
              let rec fold = function
                | 0 -> 11
                | 1 -> 2
                | n -> (n * (n - 1 + 11)) + 2 + fold (n - delta)
              in
              let inputs = Array.init 120 (fun i -> 43 * i mod 120) in
              assert_eq
                ~expected:(Ok (Array.map fold inputs))
                (Nat_jit.batch code inputs)))
        [ ("k", 2); ("j", 1); ("(N.suc k)", 1) ]);
  it "should spend fuel only on the selected seed and its chain" (fun () ->
      let source arg =
        count
        ^ {|main : N.Nat → N.Nat
main N.zero = count 4097
main (N.suc N.zero) = count 1
main (N.suc (N.suc k)) = N.suc (main |}
        ^ arg ^ ")\n"
      in
      both (source "k") (fun code ->
          assert_eq ~expected:exhausted (Nat_jit.call code 2);
          assert_eq ~expected:(Ok 4096) (Nat_jit.call code 8191);
          assert_eq ~expected:exhausted (Nat_jit.call code 8193));
      both (source "(N.suc k)") (fun code ->
          assert_eq ~expected:exhausted (Nat_jit.call code 0);
          assert_eq ~expected:(Ok 4096) (Nat_jit.call code 4096);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097)));
  it "should skip a failing odd seed even on a long even chain" (fun () ->
      let input =
        Printf.sprintf
          {|main : N.Nat → N.Nat
main N.zero = 0
main (N.suc N.zero) = N.suc %d
main (N.suc (N.suc k)) = N._+_ (main k) (main k)
|}
          max_int
      in
      both input (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 8192);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 8193);
          assert_eq ~expected:exhausted (Nat_jit.call code 8194)));
  it "should reuse different predecessor schedules in the same program"
    (fun () ->
      both
        ({|skip : N.Nat → N.Nat
skip N.zero = 0
skip (N.suc N.zero) = 3
skip (N.suc (N.suc k)) = N.suc (skip k)
walk : N.Nat → N.Nat
walk N.zero = 11
walk (N.suc N.zero) = 1
walk (N.suc (N.suc k)) = N.suc (walk (N.suc k))
|}
        ^ main "N._+_ (skip x) (N._+_ (walk x) (skip x))")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 11; 7; 4; 11; 4096 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 2048 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 2050)));
  it "should skip the other seed at zero and one" (fun () ->
      let source z s =
        count ^ "main : N.Nat → N.Nat\nmain N.zero = " ^ z
        ^ "\nmain (N.suc N.zero) = " ^ s
        ^ "\nmain (N.suc (N.suc k)) = N._+_ (main k) (main (N.suc k))\n"
      in
      both (source "count 4097" "count 5") (fun code ->
          assert_eq ~expected:exhausted (Nat_jit.call code 0);
          assert_eq ~expected:(Ok 5) (Nat_jit.call code 1);
          assert_eq ~expected:exhausted (Nat_jit.call code 2));
      both
        (source "count 7" ("N.suc " ^ string_of_int max_int))
        (fun code ->
          assert_eq ~expected:(Ok 7) (Nat_jit.call code 0);
          List.iter
            (fun i ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code i))
            [ 1; 2 ]));
  it "should charge nested work against the same pair budget" (fun () ->
      both
        (count
       ^ {|main : N.Nat → N.Nat
main N.zero = 0
main (N.suc N.zero) = 0
main (N.suc (N.suc k)) = N._+_ (count 1) (N._-_ (main k) (main (N.suc k)))
|}
        ) (fun code ->
          assert_eq ~expected:(Ok 1) (Nat_jit.call code 2049);
          assert_eq ~expected:exhausted (Nat_jit.call code 2050)));
  it "should preserve a tail call from the second base case" (fun () ->
      both
        {|main : N.Nat → N.Nat
main N.zero = 19
main (N.suc k@N.zero) = main k
main (N.suc (N.suc n)) = n
|}
        (fun code ->
          assert_eq
            ~expected:(Ok [| 19; 19; 0; 1 |])
            (Nat_jit.batch code [| 0; 1; 2; 3 |])))
