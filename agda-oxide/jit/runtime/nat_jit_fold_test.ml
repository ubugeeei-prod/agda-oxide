module Support = Nat_jit_support_test
module NatJit = Support.NatJit
module Plan = Nat_jit.Plan

let describe, assert_eq = Test.(describe, assert_eq)

let compare_inputs source inputs =
  let handle native = Result.get_ok (Support.prepare native source) in
  let reference = handle false and prepared = handle true in
  List.iter
    (fun input ->
      assert_eq
        ~expected:(NatJit.call reference input)
        (NatJit.call prepared input))
    inputs

let run () =
  describe "summarized natural folds" @@ fun it ->
  it "should agree on sums, residues, constants and large divisors" (fun () ->
      let fold term =
        "main : N.Nat → N.Nat\nmain N.zero = 17\nmain (N.suc k) = N._+_ ("
        ^ term ^ ") (main k)\n"
      in
      List.iter
        (fun term ->
          compare_inputs (fold term)
            [ 0; 1; 2; 3; 11; 100; 4095; 4096; 4097; max_int ])
        [
          "N.suc k";
          "k";
          "12";
          "N.mod-helper 0 0 k 0";
          "N.mod-helper 0 6 k 6";
          Printf.sprintf "N.mod-helper 0 %d k %d" max_int max_int;
        ]);
  it "should keep the last overflow check at zero fuel" (fun () ->
      let triangle k = k * (k + 1) / 2 in
      let sum limit =
        Printf.sprintf
          "main : N.Nat → N.Nat\n\
           main N.zero = %d\n\
           main (N.suc k) = N._+_ (N.suc k) (main k)\n"
          (max_int - triangle limit)
      in
      Support.both (sum 4096) (fun code ->
          assert_eq ~expected:(Ok max_int) (NatJit.call code 4096);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.call code 4097));
      Support.both (sum 4097) (fun code ->
          assert_eq ~expected:Support.exhausted (NatJit.call code 4098)));
  it "should recover a descending series and preserve setup errors" (fun () ->
      let series =
        "f : N.Nat → N.Nat → N.Nat → N.Nat\n\
         f a d N.zero = a\n\
         f a d (N.suc k) = N._+_ a (f (N._+_ a d) d k)\n"
      in
      List.iter
        (fun call ->
          compare_inputs
            (series ^ Support.main call)
            [ 0; 1; 2; 3; 13; 4096; 4097; 1 lsl 31; max_int ])
        [ "f 2 x x"; "f 7 0 x"; "f x 3 x"; "f 0 x 3" ]);
  it "should execute the live exit and decline a changing factor" (fun () ->
      (* This hand-built plan makes the final temporary observable from the
       exit arm. The second version adds the remaining count each time. *)
      let checked = Support.check (Support.main "x") in
      let run (factor : Plan.operand) (answer : Plan.operand) input =
        let front_end _ ~entry:_ =
          let empty output : Plan.block = { steps = [||]; output } in
          let successor : Plan.block =
            {
              steps =
                [|
                  Binary
                    {
                      dst = 6;
                      op = Difference;
                      left = Register 0;
                      right = Literal 1;
                    };
                  Binary
                    {
                      dst = 7;
                      op = Index_sum;
                      left = Register 1;
                      right = Literal 1;
                    };
                  Binary
                    { dst = 8; op = Plus; left = factor; right = Register 2 };
                  Repeat
                    {
                      dst = 9;
                      base = 0;
                      args = [| Register 6; Register 7; Register 8 |];
                    };
                |];
              output = Register 9;
            }
          in
          let body : Plan.code =
            Straight
              {
                steps =
                  [|
                    Split
                      {
                        dst = 10;
                        test = Register 0;
                        zero = empty answer;
                        successor;
                      };
                  |];
                output = Register 10;
              }
          in
          Ok
            ({
               slots = 11;
               heap = false;
               code =
                 Loop
                   {
                     setup = empty (Literal 1);
                     base = 0;
                     initial = [| Input; Literal 0; Literal 4 |];
                     body;
                     resume = None;
                   };
             }
              : Plan.t)
        in
        let prepared =
          Result.get_ok (Nat_jit.prepare ~front_end checked ~entry:0)
        in
        NatJit.call prepared input
      in
      assert_eq ~expected:(Ok 28) (run (Register 7) (Register 7) 28);
      assert_eq ~expected:(Ok 410) (run (Register 0) (Register 2) 28));
  it "should reuse only equal successful inputs in the current batch" (fun () ->
      let source =
        "main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc k) = N._+_ (N.suc k) (main k)\n"
      in
      let code = Result.get_ok (Support.prepare true source) in
      List.iter
        (fun count ->
          let inputs =
            Array.init count (fun i ->
                [| 1; 1; 129; 1; 257; 129; 0 |].(i mod 7))
          in
          let expected = Array.map (fun n -> n * (n + 1) / 2) inputs in
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs);
          let bad = Array.copy inputs in
          bad.(count - 1) <- 4097;
          assert_eq ~expected:Support.exhausted (NatJit.batch code bad);
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs))
        [ 31; 32; 128; 4096 ])
