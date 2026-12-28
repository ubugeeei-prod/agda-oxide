module Support = Nat_jit_support_test

let describe, assert_eq, require = Test.(describe, assert_eq, require)

module NatJit = Support.NatJit

let run () =
  describe "natural strides" @@ fun it ->
  let check, prepare, main, both, count, exhausted =
    Support.(check, prepare, main, both, count, exhausted)
  in
  it "should reverse successor parameters while advancing the predecessor"
    (fun () ->
      let source =
        {|fold : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
fold a N.zero b c = N._+_ (N._*_ a b) c
fold a (N.suc k) b c =
  N._+_ (N._+_ (N._*_ a (N.suc k)) (N._*_ b c))
         (fold (N.suc a) k (N.suc b) c)
|}
        ^ main "fold 2 x 5 7"
      in
      let rec expected a n b =
        if n = 0 then (a * b) + 7
        else (a * n) + (b * 7) + expected (a + 1) (n - 1) (b + 1)
      in
      let inputs = Array.init 100 (fun i -> 73 * i mod 100) in
      both source (fun code ->
          assert_eq
            ~expected:(Ok (Array.map (fun n -> expected 2 n 5) inputs))
            (NatJit.batch code inputs)));
  it "should distinguish identical entry arguments when only one changes"
    (fun () ->
      both
        ({|diff : N.Nat → N.Nat → N.Nat → N.Nat
diff a b N.zero = N._-_ a b
diff a b (N.suc k) = N._+_ (N._-_ a b) (diff (N.suc a) b k)
|}
       ^ main "diff x x x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 10; 0; 1; 8390656 |])
            (NatJit.batch code [| 4; 0; 1; 4096 |]);
          assert_eq ~expected:exhausted (NatJit.call code 4097)));
  it "should reverse independent constant strides in one fold" (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
series a N.zero b c = N._+_ (N._*_ a b) c
series a (N.suc k) b c =
  N._+_ (N._+_ (N._*_ a c) b)
         (series (N.suc (N.suc a)) k (N._+_ b 3) (N._+_ 4 c))
|}
       ^ main "series 1 x 1 1")
        (fun code ->
          let rec series a n b c =
            if n = 0 then (a * b) + c
            else (a * c) + b + series (a + 2) (n - 1) (b + 3) (c + 4)
          in
          let inputs = Array.init 100 (fun i -> 73 * i mod 100) in
          let expected = Array.map (fun n -> series 1 n 1 1) inputs in
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs)));
  it "should reconstruct several parameters from one runtime stride" (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
series a N.zero d b c = N._+_ (N._*_ a b) c
series a (N.suc k) d b c =
  N._+_ (N._+_ (N._*_ a c) b)
         (series (N._+_ a d) k d (N._+_ d b) (N._+_ 2 c))
|}
        ^ main "series x x (N._-_ x 5) 3 1")
        (fun code ->
          let rec series a n d b c =
            if n = 0 then (a * b) + c
            else (a * c) + b + series (a + d) (n - 1) d (b + d) (c + 2)
          in
          let inputs = Array.init 100 (fun i -> 73 * i mod 100) in
          let expected =
            Array.map (fun n -> series n n (max 0 (n - 5)) 3 1) inputs
          in
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs)));
  it "should distinguish a moving argument from its identical initial stride"
    (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat
series N.zero a d = a
series (N.suc k) a d =
  N._+_ (series k (N._+_ d a) d) (series k (N._+_ a d) d)
|}
       ^ main "series x x x")
        (fun code ->
          let inputs = Array.init 34 Fun.id in
          let expected = Array.map (fun n -> (n * (n + 1)) lsl n) inputs in
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs)));
  it "should check a runtime product even when the seed drops the parameter"
    (fun () ->
      let shift =
        {|shift : N.Nat → N.Nat → N.Nat → N.Nat
shift d a N.zero = 0
shift d a (N.suc k) = N.suc (shift d (N._+_ a d) k)
|}
      in
      both
        (shift ^ main "shift x 1 2")
        (fun code ->
          assert_eq ~expected:(Ok 2) (NatJit.call code (max_int / 2));
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.batch code [| 0; (max_int / 2) + 1 |]));
      both
        (shift ^ main "shift x 2 2")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.call code (max_int / 2)));
      both
        (shift ^ main "shift x 0 x")
        (fun code ->
          (* The low word of the distance is zero. *)
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.call code (1 lsl 32)));
      both
        (shift ^ main "shift 0 x x")
        (fun code ->
          assert_eq ~expected:(Ok 4096) (NatJit.call code 4096);
          assert_eq ~expected:exhausted (NatJit.call code max_int)));
  it "should check source products inside a fold with a bounded distance"
    (fun () ->
      let body = Unary_programs_test.bounded_distance () in
      both body (fun code ->
          assert_eq ~expected:(Ok 81) (NatJit.call code 9);
          (* Both terminal sums fit. The source product overflows the
             host limit, then the full word, on the first live step. *)
          List.iter
            (fun d ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (NatJit.call code d))
            [ 1 lsl 31; 1 lsl 32 ]));
  it "should recover both directions from the same fixed parameter" (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
series a N.zero d b c = N._+_ a (N._*_ b c)
series a (N.suc k) d b c =
  N._+_ (N._+_ (N._*_ a b) c)
    (series (N._-_ a d) k d (N._+_ d b) (N._-_ c 3))
|}
        ^ main "series 43 x (N._-_ x 4) 2 17")
        (fun code ->
          let rec series a n d b c =
            if n = 0 then a + (b * c)
            else
              (a * b) + c
              + series (max 0 (a - d)) (n - 1) d (b + d) (max 0 (c - 3))
          in
          let inputs = Array.init 100 (fun i -> 73 * i mod 100) in
          let expected =
            Array.map (fun n -> series 43 n (max 0 (n - 4)) 2 17) inputs
          in
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs)));
  it "should saturate the seed and live steps across a full word" (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (N._-_ a d) d k)
|}
       ^ main "series 17 x 17")
        (fun code ->
          (* Depth 16 times edge wraps to zero in a low word. *)
          let edge = 1 lsl 60 in
          assert_eq
            ~expected:(Ok [| 306; 153; 81; 17; 17; 17; 17 |])
            (NatJit.batch code [| 0; 1; 2; edge - 1; edge; edge + 1; max_int |])));
  it
    "should still reject overflow in source products when a decrement saturates"
    (fun () ->
      both
        ({|series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ (N._*_ a d) (series (N._-_ a d) d k)
|}
       ^ main "series 16 x 16")
        (fun code ->
          assert_eq ~expected:(Ok 136) (NatJit.call code 1);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.call code (1 lsl 60))));
  it "should use the recovered argument in nested calls" (fun () ->
      both
        (count
       ^ {|series : N.Nat → N.Nat → N.Nat
series a N.zero = count a
series a (N.suc k) = N._+_ (count a) (series (N._-_ a 1) k)
|}
       ^ main "series 3 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 3; 5; 6; 6; 6 |])
            (NatJit.batch code [| 0; 1; 2; 4; 4090 |]);
          assert_eq ~expected:exhausted (NatJit.call code 4091)));
  it "should reject a stride which changes with the recursive call" (fun () ->
      let reject body =
        let source =
          "move : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat\n\
           move a d e N.zero = a\n\
           move a d e (N.suc k) = N.suc (" ^ body ^ ")\n" ^ main "move x x 3 x"
        in
        match prepare true source with
        | Error (Scalar.Unsupported_entry _) -> ()
        | _ -> Test.fail ("unexpected runtime stride in " ^ body)
      in
      List.iter reject
        [
          "move (N._+_ a d) (N.suc d) e k";
          "move (N._-_ d a) d e k";
          "move (N._-_ 3 a) d e k";
          "move (N._-_ a k) d e k";
          "move (N._-_ a d) (N.suc d) e k";
          "N._+_ (move (N._-_ a d) d e k) (move (N._+_ a d) d e k)";
          "move (N._+_ a a) d e k";
          "move (N._+_ a k) d e k";
          "move (N._+_ d e) d e k";
          "move (N._+_ a d) a e k";
          "N._+_ (move (N._+_ a d) d e k) (move (N._+_ a e) d e k)";
          "N._+_ (move (N._+_ a d) d e k) (move (N._+_ a 3) d e k)";
        ]);
  it "should share a result for equivalent stride expressions" (fun () ->
      both
        ({|twice : N.Nat → N.Nat → N.Nat
twice a N.zero = a
twice a (N.suc k) =
  N._+_ (twice (N.suc (N.suc a)) k) (twice (N._+_ a 2) k)
|}
       ^ main "twice 1 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 6; 20; 56; 144 |])
            (NatJit.batch code [| 0; 1; 2; 3; 4 |])));
  it "should check both the distance and terminal sum before the seed"
    (fun () ->
      let shift d =
        Printf.sprintf
          {|shift : N.Nat → N.Nat → N.Nat
shift a N.zero = 0
shift a (N.suc k) = N.suc (shift (N._+_ a %d) k)
|}
          d
      in
      both
        (shift max_int ^ main "shift 0 x")
        (fun code ->
          assert_eq ~expected:(Ok 1) (NatJit.call code 1);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.batch code [| 0; 2 |]);
          (* Five times max_int has a small low word and a nonzero high word. *)
          assert_eq ~expected:(Error Scalar.out_of_range) (NatJit.call code 5));
      both
        (shift 3 ^ main ("shift " ^ string_of_int (max_int - 6) ^ " x"))
        (fun code ->
          assert_eq ~expected:(Ok 2) (NatJit.call code 2);
          assert_eq ~expected:(Error Scalar.out_of_range) (NatJit.call code 3);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.call code 4097)));
  it "should skip a product overflow in an unselected arm" (fun () ->
      both
        (count
        ^ Printf.sprintf
            {|shift : N.Nat → N.Nat → N.Nat
shift a N.zero = a
shift a (N.suc k) = N._+_ a (shift (N._+_ %d a) k)
main : N.Nat → N.Nat
main N.zero = shift 0 5
main (N.suc k) = count k
|}
            max_int)
        (fun code ->
          assert_eq
            ~expected:(Ok [| 0; 4096 |])
            (NatJit.batch code [| 1; 4097 |]);
          assert_eq ~expected:(Error Scalar.out_of_range) (NatJit.call code 0)));
  it "should preserve restored parameters across nested calls" (fun () ->
      both
        (count
       ^ {|series : N.Nat → N.Nat → N.Nat
series a N.zero = count a
series a (N.suc k) = N._+_ (count a) (series (N._+_ 2 a) k)
|}
       ^ main "series 0 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 4032; 0; 12 |])
            (NatJit.batch code [| 63; 0; 3 |]);
          assert_eq ~expected:exhausted (NatJit.call code 64)));
  it "should truncate source subtraction inside a reversed loop" (fun () ->
      both
        ({|count : N.Nat → N.Nat
count N.zero = 0
count (N.suc k) = N.suc (count k)

series : N.Nat → N.Nat → N.Nat
series a N.zero = a
series a (N.suc k) =
  N._+_ (count (N._-_ a 5)) (series (N.suc a) k)
|}
       ^ main "series 0 x")
        (fun code ->
          let inputs = Array.init 95 Fun.id in
          let expected n =
            let m = max 0 (n - 6) in
            n + (m * (m + 1) / 2)
          in
          assert_eq
            ~expected:(Ok (Array.map expected inputs))
            (NatJit.batch code inputs);
          assert_eq ~expected:exhausted (NatJit.call code 95);
          assert_eq ~expected:(Ok 0) (NatJit.call code 0)));
  it "should share all occurrences of the same advancing call" (fun () ->
      both
        ({|twice : N.Nat → N.Nat → N.Nat
twice a N.zero = a
twice a (N.suc k) = N._+_ (twice (N.suc a) k) (twice (N.suc a) k)
|}
       ^ main "twice 1 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 4; 12; 32; 80 |])
            (NatJit.batch code [| 0; 1; 2; 3; 4 |])));
  it "should check the terminal argument even if the seed ignores it" (fun () ->
      let source =
        {|move : N.Nat → N.Nat → N.Nat
move a N.zero = 0
move a (N.suc k) = N.suc (move (N.suc a) k)
|}
        ^ main ("move " ^ string_of_int (max_int - 2) ^ " x")
      in
      both source (fun code ->
          assert_eq ~expected:(Ok 2) (NatJit.call code 2);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.batch code [| 1; 3; 0 |]);
          assert_eq ~expected:(Ok 0) (NatJit.call code 0)));
  it "should skip terminal overflow on an inactive path" (fun () ->
      let source =
        {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (N.suc a) k)
main : N.Nat → N.Nat
main N.zero = 42
main (N.suc k) = move |}
        ^ string_of_int max_int ^ " 1\n"
      in
      both source (fun code ->
          assert_eq ~expected:(Ok 42) (NatJit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (NatJit.call code 1)));
  it "should share fuel with a seed computed at the terminal argument"
    (fun () ->
      both
        (count
       ^ {|move : N.Nat → N.Nat → N.Nat
move a N.zero = count a
move a (N.suc k) = N.suc (move (N.suc a) k)
|}
       ^ main "move 0 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 4096; 0; 2; 4096 |])
            (NatJit.batch code [| 2048; 0; 1; 2048 |]);
          assert_eq ~expected:exhausted (NatJit.call code 2049)));
  (* Each pair computes the same function. The first spells the successor
     of a bound predecessor, the second a checked addition. *)
  let successor_pairs =
    [
      ( "main : N.Nat → N.Nat\nmain N.zero = 0\nmain (N.suc k) = N.suc k\n",
        "main : N.Nat → N.Nat\nmain N.zero = 0\nmain (N.suc k) = N._+_ k 1\n",
        [ (0, Ok 0); (1, Ok 1); (max_int, Ok max_int) ] );
      ( "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc k) = N._*_ (N.suc k) (main k)\n",
        "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc k) = N._*_ (N._+_ k 1) (main k)\n",
        [
          (0, Ok 1);
          (5, Ok 120);
          (20, Ok 2432902008176640000);
          (21, Error Scalar.out_of_range);
        ] );
      ( "fib : N.Nat → N.Nat\n\
         fib N.zero = 0\n\
         fib (N.suc N.zero) = 1\n\
         fib (N.suc (N.suc n)) = N._+_ (N.suc (N.suc n)) (N._+_ (fib (N.suc \
         n)) (fib n))\n" ^ main "fib x",
        "fib : N.Nat → N.Nat\n\
         fib N.zero = 0\n\
         fib (N.suc N.zero) = 1\n\
         fib (N.suc (N.suc n)) = N._+_ (N._+_ n 2) (N._+_ (fib (N.suc n)) (fib \
         n))\n" ^ main "fib x",
        [ (0, Ok 0); (1, Ok 1); (2, Ok 3); (3, Ok 7) ] );
    ]
  in
  it "should read the successor of a bound predecessor without a check"
    (fun () ->
      List.iter
        (fun (reused, checked, cases) ->
          List.iter
            (fun body ->
              both body (fun code ->
                  List.iter
                    (fun (n, expected) ->
                      assert_eq ~expected (NatJit.call code n))
                    cases))
            [ reused; checked ];
          (* Count checked additions in the lowered program. This property
             holds even when the execution path owns no machine code. *)
          let additions body =
            let module Plan = Nat_jit.Plan in
            let rec block (b : Plan.block) =
              Array.fold_left
                (fun n -> function
                  | Plan.Binary { op = Plus; _ } -> n + 1
                  | Split { zero; successor; _ } ->
                      n + block zero + block successor
                  | _ -> n)
                0 b.steps
            in
            let rec code (c : Plan.code) =
              match c with
              | Straight b -> block b
              | Loop { setup; body; resume; _ } -> (
                  block setup + code body
                  + match resume with None -> 0 | Some (_, next) -> code next)
            in
            let checked = check body in
            let entry = Check.Hir.global_count checked - 1 in
            code (Result.get_ok (Nat_erased.front_end checked ~entry)).code
          in
          require
            (additions reused < additions checked)
            "kept the successor check")
        successor_pairs)
