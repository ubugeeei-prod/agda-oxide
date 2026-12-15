module Support = Nat_jit_support_test

let describe, assert_eq, require = Test.(describe, assert_eq, require)

module NatJit = Support.NatJit

let run () =
  describe "natural division" @@ fun it ->
  let prepare, main, both = Support.(prepare, main, both) in
  (* The defining equations of both builtins, followed literally. *)
  let rec div_helper k m n j =
    if n = 0 then k
    else if j = 0 then div_helper (k + 1) m (n - 1) m
    else div_helper k m (n - 1) (j - 1)
  in
  let rec mod_helper k m n j =
    if n = 0 then k
    else if j = 0 then mod_helper 0 m (n - 1) m
    else mod_helper (k + 1) m (n - 1) (j - 1)
  in
  it "should divide by a literal through both division helpers" (fun () ->
      List.iter
        (fun (k, m, j) ->
          List.iter
            (fun (name, reference) ->
              let call = Printf.sprintf "N.%s %s %d x %s" name k m j in
              both (main call) (fun code ->
                  for n = 0 to 200 do
                    let k = Option.value ~default:n (int_of_string_opt k) in
                    let j = Option.value ~default:n (int_of_string_opt j) in
                    assert_eq
                      ~expected:(Ok (reference k m n j))
                      (NatJit.call code n)
                  done))
            [ ("div-helper", div_helper); ("mod-helper", mod_helper) ])
        [
          ("0", 6, "6");
          ("3", 6, "6");
          ("0", 0, "0");
          ("0", 6, "2");
          ("5", 4, "9");
          ("x", 3, "3");
          ("2", 5, "x");
        ]);
  it "should agree with the division closed form on large naturals" (fun () ->
      let body =
        main "N._+_ (N._*_ (N.div-helper 0 9 x 9) 10) (N.mod-helper 0 9 x 9)"
      in
      both body (fun code ->
          List.iter
            (fun n -> assert_eq ~expected:(Ok n) (NatJit.call code n))
            [ 0; 9; 10; 12345; max_int - 1; max_int ]);
      (* A host that maps the identity also maps constant division. *)
      let size body = NatJit.code_size (Result.get_ok (prepare true body)) in
      require
        (size body > 0 = (size (main "x") > 0))
        "division fell back to the portable evaluator");
  it "should check the sum only on the selected division arm" (fun () ->
      let near = max_int - 3 in
      let run body inputs =
        both (main body) (fun code ->
            List.iter
              (fun (n, expected) -> assert_eq ~expected (NatJit.call code n))
              inputs)
      in
      run
        (Printf.sprintf "N.mod-helper %d 6 x 6" near)
        [
          (3, Ok max_int); (4, Error Scalar.out_of_range); (7, Ok 0); (10, Ok 3);
        ];
      run
        (Printf.sprintf "N.div-helper %d 6 x 6" max_int)
        [ (6, Ok max_int); (7, Error Scalar.out_of_range) ];
      run
        (Printf.sprintf "N.div-helper %d 6 x 2" max_int)
        [ (2, Ok max_int); (3, Error Scalar.out_of_range) ]);
  it "should divide by the largest literal without forming its successor"
    (fun () ->
      let m = string_of_int max_int in
      List.iter
        (fun (body, expected) ->
          both (main body) (fun code ->
              List.iter
                (fun n ->
                  assert_eq ~expected:(Ok (expected n)) (NatJit.call code n))
                [ 0; 1; 2; max_int ]))
        [
          ("N.div-helper 0 " ^ m ^ " x " ^ m, fun _ -> 0);
          ("N.mod-helper 0 " ^ m ^ " x " ^ m, Fun.id);
          ("N.div-helper 0 " ^ m ^ " x 0", fun n -> min n 1);
          ("N.mod-helper 0 " ^ m ^ " x 0", fun n -> max 0 (n - 1));
        ]);
  it "should divide by a runtime divisor in every helper form" (fun () ->
      (* The input supplies m. Other arguments are literals or the input. *)
      List.iter
        (fun (k, n, j) ->
          List.iter
            (fun (name, reference) ->
              let call = Printf.sprintf "N.%s %s x %s %s" name k n j in
              both (main call) (fun code ->
                  for m = 0 to 120 do
                    let value s =
                      Option.value ~default:m (int_of_string_opt s)
                    in
                    assert_eq
                      ~expected:(Ok (reference (value k) m (value n) (value j)))
                      (NatJit.call code m)
                  done))
            [ ("div-helper", div_helper); ("mod-helper", mod_helper) ])
        [
          ("0", "100", "x"); ("4", "77", "x"); ("0", "x", "x"); ("2", "90", "3");
        ]);
  it "should divide by the successor of the largest runtime natural" (fun () ->
      let body =
        main "N._+_ (N.div-helper 0 x 12345 x) (N.mod-helper 0 x 12345 x)"
      in
      both body (fun code ->
          List.iter
            (fun (m, expected) ->
              assert_eq ~expected:(Ok expected) (NatJit.call code m))
            [
              (0, 12345); (1, 6173); (12344, 1); (12345, 12345); (max_int, 12345);
            ]));
  it "should limit a program to eight runtime divisions" (fun () ->
      let sum count =
        main
          (String.concat ""
             (List.init count (fun i ->
                  Printf.sprintf "N._+_ (N.mod-helper 0 x %d x) (" (i + 10)))
          ^ "0" ^ String.make count ')')
      in
      both (sum 8) (fun code ->
          assert_eq
            ~expected:
              (Ok
                 (List.fold_left ( + ) 0
                    (List.init 8 (fun i -> (i + 10) mod 4))))
            (NatJit.call code 3));
      assert_eq
        ~expected:
          (Error (Scalar.Limit "expected at most 8 runtime natural divisions"))
        (prepare true (sum 9)));
  it "should divide by a fixed literal inside a fold" (fun () ->
      let body =
        {|digits : N.Nat → N.Nat → N.Nat
digits d N.zero = 0
digits d (N.suc k) = N._+_ (N.mod-helper 0 d k d) (digits d k)
|}
        ^ main "digits 9 x"
      in
      both body (fun code ->
          let inputs = Array.init 4097 Fun.id in
          let expected =
            Array.map
              (fun n -> (45 * (n / 10)) + (n mod 10 * ((n mod 10) - 1) / 2))
              inputs
          in
          assert_eq
            ~expected:(Ok (Array.sub expected 0 4096))
            (NatJit.batch code (Array.sub inputs 0 4096));
          assert_eq ~expected:(Ok expected.(4096)) (NatJit.call code 4096);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (NatJit.call code 4097)))
