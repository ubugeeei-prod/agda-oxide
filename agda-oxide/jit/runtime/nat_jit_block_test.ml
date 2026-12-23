let assert_eq, require = Test.(assert_eq, require)
let both = Nat_jit_support_test.both

module NatJit = Nat_jit_support_test.NatJit

let register it =
  it "should keep batch registers private across nested cases and errors"
    (fun () ->
      let body =
        {|
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc N.zero) = 42
main (N.suc (N.suc n)) = N._*_ n n
|}
      in
      both body (fun code ->
          let inputs = Array.init 4096 (fun i -> i mod 5) in
          let original = Array.copy inputs in
          let expected = Array.map (fun i -> [| 7; 42; 0; 1; 4 |].(i)) inputs in
          let first = Result.get_ok (NatJit.batch code inputs) in
          assert_eq ~expected first;
          assert_eq ~expected:original inputs;
          first.(0) <- 999;
          List.iter
            (fun bad ->
              require (Result.is_error (NatJit.batch code bad)) "invalid batch")
            [ [||]; Array.make 4097 0; [| 0; -1 |] ];
          assert_eq ~expected:(Error Scalar.out_of_range)
            (NatJit.batch code [| 0; max_int; 1 |]);
          assert_eq ~expected:(Ok expected) (NatJit.batch code inputs)))
