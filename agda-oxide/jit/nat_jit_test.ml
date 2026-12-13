let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "nat_jit" @@ fun it ->
  let check body =
    let source =
      Source.of_string
        ("module sample where\nimport Agda.Builtin.Nat as N\n" ^ body)
    in
    match Check.run ~path:"sample.agda" source with
    | Ok checked -> checked
    | Error diagnostic -> Test.fail diagnostic.message
  in
  let prepare native body =
    let checked = check body in
    Nat_jit.prepare ~native checked ~entry:(Check.Hir.global_count checked - 1)
  in
  let main expr = "main : N.Nat → N.Nat\nmain x = " ^ expr ^ "\n" in
  let both body action =
    List.iter
      (fun native -> action (Result.get_ok (prepare native body)))
      [ false; true ]
  in
  it "should evaluate one compiled expression at many distinct inputs"
    (fun () ->
      let body =
        "offset : N.Nat\n\
         offset = 5\n\
         affine : N.Nat → N.Nat → N.Nat\n\
         affine a b = N._+_ (N._*_ a 3) b\n\
         square : N.Nat → N.Nat\n\
         square y = N._*_ y y\n"
        ^ main "N.suc (N._-_ (affine (square x) offset) 20)"
      in
      both body (fun code ->
          Gc.full_major ();
          for i = 0 to 10_000 do
            assert_eq
              ~expected:(Ok (1 + max 0 ((3 * i * i) - 15)))
              (Nat_jit.call code i)
          done;
          require
            (Result.is_error (Nat_jit.call code (-1)))
            "accepted a negative input"));
  it "should keep overflow sticky across discarded arguments and zero products"
    (fun () ->
      let constant = "ignore : N.Nat → N.Nat\nignore _ = 5\n" in
      List.iter
        (fun body ->
          both body (fun code ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code max_int);
              require
                (Result.is_ok (Nat_jit.call code 0))
                "overflow changed the next invocation"))
        [
          main "N.suc x";
          main "N._*_ (N.suc x) 0";
          constant ^ main "ignore (N._+_ x x)";
        ];
      both (main "N._*_ x x") (fun code ->
          let over = 1 lsl 32 in
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code over);
          let edge = (1 lsl 31) - 1 in
          assert_eq ~expected:(Ok (edge * edge)) (Nat_jit.call code edge);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code (edge + 1)));
      both (main "N._-_ 3 x") (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code max_int);
          assert_eq ~expected:(Ok 2) (Nat_jit.call code 1)));
  it "should bind runtime helpers in order through the 64th argument" (fun () ->
      let many n =
        let names =
          List.init n (fun i -> Printf.sprintf "x%d" i) |> String.concat " "
        in
        let args = List.init n (function 0 -> "x" | i -> string_of_int i) in
        Printf.sprintf "pick : (%s : N.Nat) → N.Nat\npick %s = N._-_ x%d x0\n"
          names names (n - 1)
        ^ main ("pick " ^ String.concat " " args)
      in
      both (many 64) (fun code ->
          assert_eq ~expected:(Ok 58) (Nat_jit.call code 5);
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 64));
      (match prepare true (many 65) with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "accepted a 65th parameter");
      let choose =
        "choose : N.Nat → N.Nat → N.Nat → N.Nat\nchoose _ y _ = y\n"
      in
      both
        (choose ^ main "choose (N.suc x) 42 x")
        (fun code ->
          assert_eq ~expected:(Ok 42) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int)));
  it "should reject unrepresented functions before publishing code" (fun () ->
      List.iter
        (fun body ->
          match prepare true body with
          | Error (Scalar.Unsupported_entry _) -> ()
          | _ -> Test.fail "unexpected runtime entry")
        [
          "postulate main : N.Nat → N.Nat\n";
          "main : N.Nat\nmain = 0\n";
          "main : {x : N.Nat} → N.Nat\nmain {x} = x\n";
          "main : N.Nat → N.Nat\nmain N.zero = 0\nmain (N.suc x) = x\n";
          "postulate unknown : N.Nat\n" ^ main "N._+_ x unknown";
        ]);
  it "should bound expansion even when a helper discards its input" (fun () ->
      let aliases n =
        "a0 : N.Nat\na0 = 0\n"
        ^ String.concat ""
            (List.init n (fun i ->
                 Printf.sprintf "a%d : N.Nat\na%d = a%d\n" (i + 1) (i + 1) i))
        ^ main ("a" ^ string_of_int n)
      in
      both (aliases 252) (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 77));
      assert_eq ~expected:(Error Scalar.visit_limit)
        (prepare true (aliases 253)))
