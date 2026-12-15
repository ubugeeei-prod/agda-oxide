let describe, assert_eq, require = Test.(describe, assert_eq, require)

(* Every program goes through the erased front end (decision 1354). *)
module Nat_jit = struct
  include Nat_jit

  let front_end = Nat_erased.front_end

  let prepare ?native ?arena checked ~entry =
    prepare ~front_end ?native ?arena checked ~entry

  let object_code ?arena ~max_bytes checked ~entry =
    object_code ~front_end ?arena ~max_bytes checked ~entry

  let dump ?arena ~max_bytes checked ~entry =
    dump ~front_end ?arena ~max_bytes checked ~entry
end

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
  it "should keep a prepared entry bound to its checked helper across edits"
    (fun () ->
      let revision delta =
        let checked =
          check
            (Printf.sprintf "helper : N.Nat → N.Nat\nhelper n = N._+_ n %d\n%s"
               delta (main "helper x"))
        in
        let entry = Check.Hir.global_count checked - 1 in
        let compile native =
          Result.get_ok (Nat_jit.prepare ~native checked ~entry)
        in
        (entry, [ compile false; compile true ])
      in
      let entry, original = revision 1 in
      let same_slot, edited = revision 2 in
      assert_eq ~expected:entry same_slot;
      let check_handles expected handles =
        List.iter
          (fun code ->
            assert_eq ~expected:(Ok expected) (Nat_jit.batch code [| 0; 9 |]);
            assert_eq ~expected:(Error Scalar.out_of_range)
              (Nat_jit.batch code [| 0; max_int; 9 |]);
            assert_eq ~expected:(Ok expected.(1)) (Nat_jit.call code 9))
          handles
      in
      check_handles [| 1; 10 |] original;
      check_handles [| 2; 11 |] edited;
      check_handles [| 1; 10 |] original);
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
          let first = Result.get_ok (Nat_jit.batch code inputs) in
          assert_eq ~expected first;
          assert_eq ~expected:original inputs;
          first.(0) <- 999;
          List.iter
            (fun bad ->
              require (Result.is_error (Nat_jit.batch code bad)) "invalid batch")
            [ [||]; Array.make 4097 0; [| 0; -1 |] ];
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.batch code [| 0; max_int; 1 |]);
          assert_eq ~expected:(Ok expected) (Nat_jit.batch code inputs)));
  it "should enforce the exact unary object budget" (fun () ->
      let checked = check (main "x") in
      let entry = Check.Hir.global_count checked - 1 in
      let emit max_bytes = Nat_jit.object_code ~max_bytes checked ~entry in
      let length = String.length (Result.get_ok (emit max_int)) in
      require (length > 0 && Result.is_ok (emit length)) "object at limit";
      assert_eq
        ~expected:(Error (Scalar.Limit "native object byte budget exhausted"))
        (emit (length - 1)));
  it "should report the object ABI from one lowering" (fun () ->
      let arena = 128 in
      let verify body expected_arena =
        let checked = check body in
        let entry = Check.Hir.global_count checked - 1 in
        let calls = ref 0 in
        let front_end checked ~entry =
          incr calls;
          Nat_erased.front_end checked ~entry
        in
        let object_ =
          Result.get_ok
            (Nat_jit.object_file ~front_end ~arena ~max_bytes:max_int checked
               ~entry)
        in
        assert_eq ~expected:1 !calls;
        assert_eq ~expected:expected_arena object_.arena;
        assert_eq ~expected:(Ok object_.bytes)
          (Nat_jit.object_code ~arena ~max_bytes:max_int checked ~entry)
      in
      verify (main "x") 0;
      verify
        ({|data Box : Set where
  box : N.Nat → Box

unbox : Box → N.Nat
unbox (box n) = n
|}
       ^ main "unbox (box x)")
        arena);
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
  it "should bind runtime helpers in order and bound their arguments" (fun () ->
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
      (* Each argument costs a visit, so the visit budget bounds a call. *)
      both (many 65) (fun code ->
          assert_eq ~expected:(Ok 59) (Nat_jit.call code 5));
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Result.map ignore (prepare true (many 300)));
      let choose =
        "choose : N.Nat → N.Nat → N.Nat → N.Nat\nchoose _ y _ = y\n"
      in
      both
        (choose ^ main "choose (N.suc x) 42 x")
        (fun code ->
          assert_eq ~expected:(Ok 42) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int)));
  it "should distinguish zero and successive predecessors in one entry"
    (fun () ->
      both
        "main : N.Nat → N.Nat\n\
         main N.zero = 7\n\
         main (N.suc N.zero) = 11\n\
         main (N.suc (N.suc n)) = n\n" (fun code ->
          List.iter
            (fun (input, expected) ->
              assert_eq ~expected:(Ok expected) (Nat_jit.call code input))
            [ (0, 7); (1, 11); (2, 0); (42, 40); (max_int, max_int - 2) ]));
  it
    "should bind predecessors before later parameters and select computed cases"
    (fun () ->
      let body =
        "choose : N.Nat → N.Nat → N.Nat\n\
         choose N.zero n = N._*_ n 1000\n\
         choose (N.suc k) N.zero = k\n\
         choose (N.suc k) (N.suc m) = N._+_ (N._*_ k 3) m\n"
        ^ main "N.suc (choose (N._-_ x 5) (N._-_ x 10))"
      in
      both body (fun code ->
          for x = 0 to 4095 do
            let expected =
              if x <= 5 then 1
              else if x <= 10 then x - 5
              else 1 + (3 * (x - 6)) + (x - 11)
            in
            assert_eq ~expected:(Ok expected) (Nat_jit.call code x)
          done));
  it
    "should select the failure flag with the value and preserve earlier \
     failures" (fun () ->
      let choose no yes arg =
        "choose : N.Nat → N.Nat → N.Nat\nchoose n N.zero = " ^ no
        ^ "\nchoose n (N.suc k) = " ^ yes ^ "\n"
        ^ main ("choose " ^ arg ^ " x")
      in
      both
        (choose "N.suc n" "k" (string_of_int max_int))
        (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 1);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 0);
          assert_eq ~expected:(Ok 5) (Nat_jit.call code 6));
      both (choose "n" "N._*_ n n" "4294967296") (fun code ->
          assert_eq ~expected:(Ok (1 lsl 32)) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1));
      both (choose "0" "k" "(N.suc x)") (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int)));
  it "should count even the untaken arm against the same visit limit" (fun () ->
      let program n =
        "a0 : N.Nat\na0 = 0\n"
        ^ String.concat ""
            (List.init n (fun i ->
                 Printf.sprintf "a%d : N.Nat\na%d = a%d\n" (i + 1) (i + 1) i))
        ^ "main : N.Nat → N.Nat\nmain N.zero = 7\nmain (N.suc _) = a"
        ^ string_of_int n ^ "\n"
      in
      both (program 252) (fun code ->
          assert_eq ~expected:(Ok 7) (Nat_jit.call code 0));
      assert_eq ~expected:(Error Scalar.visit_limit)
        (prepare true (program 253)));
  it "should update a recursive tuple in parallel and reuse its registers"
    (fun () ->
      let fib =
        "fib : N.Nat → N.Nat → N.Nat → N.Nat\n\
         fib a b N.zero = a\n\
         fib a b (N.suc n) = fib b (N._+_ a b) n\n"
      in
      both
        (fib ^ main "fib 0 1 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 0; 1; 1; 2; 55; 12586269025; 0 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 10; 50; 0 |]);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 100);
          assert_eq ~expected:(Ok 55) (Nat_jit.call code 10));
      both
        (fib ^ main "fib 5 (N.suc x) 0")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int);
          assert_eq ~expected:(Ok 5) (Nat_jit.call code 0)));
  it "should preserve a four-register rotation and ignore untaken overflow"
    (fun () ->
      let rotate =
        "rotate : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat\n\
         rotate a b c N.zero = a\n\
         rotate a b c (N.suc k) = rotate b c (N.suc a) k\n"
      in
      both
        (rotate ^ main "rotate 10 20 30 x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 10; 20; 30; 11; 21; 31; 12 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 4; 5; 6 |]));
      both
        (rotate ^ main ("rotate " ^ string_of_int max_int ^ " 1 2 x"))
        (fun code ->
          assert_eq ~expected:(Ok max_int) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1)));
  it "should select complete tail arguments across nested cases" (fun () ->
      let steps =
        "step : N.Nat → N.Nat → N.Nat → N.Nat\n\
         step N.zero a k = a\n\
         step (N.suc n) a N.zero = step n (N._+_ a 2) 1\n\
         step (N.suc n) a (N.suc k) = step n (N._+_ a 3) k\n"
      in
      both
        (steps ^ main "step x 0 0")
        (fun code ->
          for i = 0 to 128 do
            assert_eq ~expected:(Ok (5 * i / 2)) (Nat_jit.call code i)
          done));
  it "should charge only taken backedges and keep fuel local to each input"
    (fun () ->
      let limit = Error (Scalar.Limit "natural recursion budget exhausted") in
      both "main : N.Nat → N.Nat\nmain N.zero = 42\nmain (N.suc n) = main n\n"
        (fun code ->
          assert_eq ~expected:limit (Nat_jit.call code max_int);
          assert_eq ~expected:limit (Nat_jit.batch code [| 1; 4097 |]);
          assert_eq
            ~expected:(Ok [| 42; 42; 42 |])
            (Nat_jit.batch code [| 4096; 0; 4096 |])));
  it "should prioritize overflow even on the last permitted step" (fun () ->
      let start = string_of_int (max_int - 4096) in
      let program =
        "count : N.Nat → N.Nat → N.Nat\n\
         count a N.zero = a\n\
         count a (N.suc n) = count (N.suc a) n\n"
        ^ main ("count " ^ start ^ " x")
      in
      both program (fun code ->
          assert_eq ~expected:(Ok max_int) (Nat_jit.call code 4096);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 4097)));
  it "should reuse the predecessor result in both arguments" (fun () ->
      both
        "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc x) = N._+_ (main x) (main x)\n" (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 1024; 2; 1 lsl 61 |])
            (Nat_jit.batch code [| 0; 10; 1; 61 |]);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 62)));
  it "should keep the original scrutinee and its predecessor distinct"
    (fun () ->
      let program =
        "sum : N.Nat → N.Nat\n\
         sum N.zero = 0\n\
         sum n@(N.suc k) = N._+_ n (sum k)\n" ^ main "sum (N._-_ x 1)"
      in
      both program (fun code ->
          assert_eq
            ~expected:(Ok [| 0; 0; 1; 55; 8390656 |])
            (Nat_jit.batch code [| 0; 1; 2; 11; 4097 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4098)));
  it "should count each fold step once and keep overflow sticky" (fun () ->
      let body z expr =
        "main : N.Nat → N.Nat\nmain N.zero = " ^ z ^ "\nmain (N.suc x) = "
        ^ expr ^ "\n"
      in
      both (body "0" "N.suc (main x)") (fun code ->
          assert_eq ~expected:(Ok 4096) (Nat_jit.call code 4096);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.batch code [| 2; max_int |]));
      both
        (body (string_of_int (max_int - 4096)) "N.suc (main x)")
        (fun code ->
          assert_eq ~expected:(Ok max_int) (Nat_jit.call code 4096);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 4097));
      both
        (body (string_of_int max_int) "N._*_ (N.suc (main x)) 0")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 2);
          assert_eq ~expected:(Ok max_int) (Nat_jit.call code 0)));
  it "should keep the base of an exponent fixed for each input" (fun () ->
      let pow =
        "pow : N.Nat → N.Nat → N.Nat\n\
         pow b N.zero = 1\n\
         pow b (N.suc k) = N._*_ b (pow b k)\n"
      in
      both
        (pow ^ main "pow x x")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 1; 27; 437893890380859375; 4; 1 |])
            (Nat_jit.batch code [| 0; 3; 15; 2; 0 |]);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 16));
      both
        (pow ^ main "pow (N.suc x) 0")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int);
          assert_eq ~expected:(Ok 1) (Nat_jit.call code 0)));
  it "should supply the runtime input to a closed unary definition" (fun () ->
      let entry term = "main : N.Nat → N.Nat\nmain = " ^ term ^ "\n" in
      List.iter
        (fun term ->
          both
            ("pow : N.Nat → N.Nat → N.Nat\n\
              pow b N.zero = 1\n\
              pow b (N.suc k) = N._*_ b (pow b k)\n" ^ entry term)
            (fun code ->
              assert_eq
                ~expected:(Ok [| 1; 4; 1 lsl 61 |])
                (Nat_jit.batch code [| 0; 2; 61 |]);
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.batch code [| 1; 62 |])))
        [ "pow 2"; "λ n → pow 2 n" ];
      both
        ("dec : N.Nat → N.Nat\ndec = N._-_ 7\n" ^ entry "dec")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 7; 4; 0 |])
            (Nat_jit.batch code [| 0; 3; 8 |]));
      both (entry "N.suc") (fun code ->
          assert_eq ~expected:(Ok 43) (Nat_jit.call code 42);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code max_int)));
  it "should bind the predecessor before later fixed parameters" (fun () ->
      let scale =
        "scale : N.Nat → N.Nat → N.Nat → N.Nat\n\
         scale a N.zero b = b\n\
         scale a (N.suc k) b = N._+_ a (scale a k b)\n"
      in
      both
        (scale ^ main "scale (N.suc x) x 7")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 16781319; 7; 13; 19 |])
            (Nat_jit.batch code [| 4096; 0; 2; 3 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4097)));
  it "should preserve a trailing parameter inside repeated calls" (fun () ->
      both
        ("twice : N.Nat → N.Nat → N.Nat\n\
          twice N.zero b = b\n\
          twice (N.suc k) b = N._+_ (twice k b) (twice k b)\n"
       ^ main "twice x 3")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 3; 48; 6 |])
            (Nat_jit.batch code [| 0; 4; 1 |])));
  let count =
    "count : N.Nat → N.Nat\n\
     count N.zero = 0\n\
     count (N.suc k) = N.suc (count k)\n"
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
  let exhausted = Error (Scalar.Limit "natural recursion budget exhausted") in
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
            (Nat_jit.batch code [| 0; 1; 2; 3 |])));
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
            (Nat_jit.batch code inputs)));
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
            (Nat_jit.batch code [| 4; 0; 1; 4096 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097)));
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
          assert_eq ~expected:(Ok expected) (Nat_jit.batch code inputs)));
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
          assert_eq ~expected:(Ok expected) (Nat_jit.batch code inputs)));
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
          assert_eq ~expected:(Ok expected) (Nat_jit.batch code inputs)));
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
          assert_eq ~expected:(Ok 2) (Nat_jit.call code (max_int / 2));
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.batch code [| 0; (max_int / 2) + 1 |]));
      both
        (shift ^ main "shift x 2 2")
        (fun code ->
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code (max_int / 2)));
      both
        (shift ^ main "shift x 0 x")
        (fun code ->
          (* The low word of the distance is zero. *)
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code (1 lsl 32)));
      both
        (shift ^ main "shift 0 x x")
        (fun code ->
          assert_eq ~expected:(Ok 4096) (Nat_jit.call code 4096);
          assert_eq ~expected:exhausted (Nat_jit.call code max_int)));
  it "should check source products inside a fold with a bounded distance"
    (fun () ->
      let body =
        {|series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = 0
series a d (N.suc k) = N._+_ (N._*_ a d) (series (N._+_ a d) d k)
|}
        ^ main "series 0 x 2"
      in
      both body (fun code ->
          assert_eq ~expected:(Ok 81) (Nat_jit.call code 9);
          (* Both terminal sums fit. The source product overflows the
             host limit, then the full word, on the first live step. *)
          List.iter
            (fun d ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code d))
            [ 1 lsl 31; 1 lsl 32 ]);
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let text =
        Result.get_ok (Nat_jit.dump ~max_bytes:max_int checked ~entry)
      in
      let count op =
        String.split_on_char ' ' text
        |> List.filter (String.starts_with ~prefix:op)
        |> List.length
      in
      (* One high half in setup and one in source arithmetic. *)
      assert_eq ~expected:2 (count "umulhi");
      assert_eq ~expected:3 (count "imul"));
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
          assert_eq ~expected:(Ok expected) (Nat_jit.batch code inputs)));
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
            (Nat_jit.batch code
               [| 0; 1; 2; edge - 1; edge; edge + 1; max_int |])));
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
          assert_eq ~expected:(Ok 136) (Nat_jit.call code 1);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code (1 lsl 60))));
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
            (Nat_jit.batch code [| 0; 1; 2; 4; 4090 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4091)));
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
            (Nat_jit.batch code [| 0; 1; 2; 3; 4 |])));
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
          assert_eq ~expected:(Ok 1) (Nat_jit.call code 1);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.batch code [| 0; 2 |]);
          (* Five times max_int has a small low word and a nonzero high word. *)
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 5));
      both
        (shift 3 ^ main ("shift " ^ string_of_int (max_int - 6) ^ " x"))
        (fun code ->
          assert_eq ~expected:(Ok 2) (Nat_jit.call code 2);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 3);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.call code 4097)));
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
            (Nat_jit.batch code [| 1; 4097 |]);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 0)));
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
            (Nat_jit.batch code [| 63; 0; 3 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 64)));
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
            (Nat_jit.batch code inputs);
          assert_eq ~expected:exhausted (Nat_jit.call code 95);
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 0)));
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
            (Nat_jit.batch code [| 0; 1; 2; 3; 4 |])));
  it "should check the terminal argument even if the seed ignores it" (fun () ->
      let source =
        {|move : N.Nat → N.Nat → N.Nat
move a N.zero = 0
move a (N.suc k) = N.suc (move (N.suc a) k)
|}
        ^ main ("move " ^ string_of_int (max_int - 2) ^ " x")
      in
      both source (fun code ->
          assert_eq ~expected:(Ok 2) (Nat_jit.call code 2);
          assert_eq ~expected:(Error Scalar.out_of_range)
            (Nat_jit.batch code [| 1; 3; 0 |]);
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 0)));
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
          assert_eq ~expected:(Ok 42) (Nat_jit.call code 0);
          assert_eq ~expected:(Error Scalar.out_of_range) (Nat_jit.call code 1)));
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
            (Nat_jit.batch code [| 2048; 0; 1; 2048 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 2049)));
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
                      assert_eq ~expected (Nat_jit.call code n))
                    cases))
            [ reused; checked ];
          let size body =
            Nat_jit.code_size (Result.get_ok (prepare true body))
          in
          if size checked > 0 then
            require (size reused < size checked) "kept the successor check")
        successor_pairs);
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
                      (Nat_jit.call code n)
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
            (fun n -> assert_eq ~expected:(Ok n) (Nat_jit.call code n))
            [ 0; 9; 10; 12345; max_int - 1; max_int ]);
      (* A host that maps the identity also maps constant division. *)
      let size body = Nat_jit.code_size (Result.get_ok (prepare true body)) in
      require
        (size body > 0 = (size (main "x") > 0))
        "division fell back to the portable evaluator");
  it "should check the sum only on the selected division arm" (fun () ->
      let near = max_int - 3 in
      let run body inputs =
        both (main body) (fun code ->
            List.iter
              (fun (n, expected) -> assert_eq ~expected (Nat_jit.call code n))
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
                  assert_eq ~expected:(Ok (expected n)) (Nat_jit.call code n))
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
                      (Nat_jit.call code m)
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
              assert_eq ~expected:(Ok expected) (Nat_jit.call code m))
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
            (Nat_jit.call code 3));
      assert_eq
        ~expected:
          (Error (Scalar.Limit "expected at most 8 runtime natural divisions"))
        (prepare true (sum 9)));
  it "should pass a placeholder for an irrelevant instance argument" (fun () ->
      (* The standard library's NonZero, _/_ and _%_, transcribed. *)
      let body =
        {|data ⊥ : Set where
record ⊤ : Set where
  constructor tt
data Bool : Set where
  false true : Bool
T : Bool → Set
T true = ⊤
T false = ⊥
positive : N.Nat → Bool
positive N.zero = false
positive (N.suc _) = true
record NonZero (n : N.Nat) : Set where
  field nonZero : T (positive n)
instance
  nonZero : {n : N.Nat} → NonZero (N.suc n)
  nonZero = record { nonZero = tt }
_/_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m / N.suc n = N.div-helper 0 n m n
_%_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m % N.suc n = N.mod-helper 0 n m n
|}
        ^ main "N._+_ (N._*_ (x / 10) 100) (x % N.suc (x % 7))"
      in
      both body (fun code ->
          for n = 0 to 500 do
            assert_eq
              ~expected:(Ok ((n / 10 * 100) + (n mod ((n mod 7) + 1))))
              (Nat_jit.call code n)
          done));
  it "should skip irrelevant arguments of recursive helpers" (fun () ->
      let unit = "record ⊤ : Set where\n  constructor tt\n" in
      List.iter
        (fun (body, reference) ->
          both (unit ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (* A tail call passing a new irrelevant term. *)
          ( "count : N.Nat → .⊤ → N.Nat → N.Nat\n\
             count a _ N.zero = a\n\
             count a p (N.suc n) = count (N.suc a) tt n\n" ^ main "count 0 tt x",
            Fun.id );
          (* Primitive recursion passing the bound irrelevant variable. *)
          ( "sum : .⊤ → N.Nat → N.Nat\n\
             sum _ N.zero = 0\n\
             sum p (N.suc k) = N._+_ (N.suc k) (sum p k)\n" ^ main "sum tt x",
            fun n -> n * (n + 1) / 2 );
          (* An advancing parameter beside an irrelevant one. *)
          ( "series : N.Nat → .⊤ → N.Nat → N.Nat\n\
             series a _ N.zero = a\n\
             series a p (N.suc k) = N._+_ a (series (N._+_ a 3) tt k)\n"
            ^ main "series 2 tt x",
            fun n -> (2 * (n + 1)) + (3 * n * (n + 1) / 2) );
          (* Two preceding answers with an irrelevant argument first. *)
          ( "fib : .⊤ → N.Nat → N.Nat\n\
             fib _ N.zero = 0\n\
             fib _ (N.suc N.zero) = 1\n\
             fib p (N.suc (N.suc n)) = N._+_ (fib p (N.suc n)) (fib tt n)\n"
            ^ main "fib tt (N._-_ x 210)",
            fun n ->
              let rec go a b k = if k = 0 then a else go b (a + b) (k - 1) in
              go 0 1 (max 0 (n - 210)) );
        ]);
  it "should carry Booleans as words through helpers and splits" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b
not : Bool → Bool
not true = false
not false = true
even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n
flag : Bool
flag = true
|}
      in
      List.iter
        (fun (body, reference) ->
          (* Within the step budget even for the fold, whose step runs a
             nested loop of about k / 2 steps. *)
          both (prelude ^ body) (fun code ->
              for n = 0 to 100 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          ( main
              "N._+_ (pick (N._<_ x 10) (N._*_ x x) (N._+_ x 1)) (pick (not \
               (even x)) 1000 0)",
            fun n ->
              (if n < 10 then n * n else n + 1)
              + if n mod 2 = 1 then 1000 else 0 );
          ( main "pick (N._==_ x 7) 1 (pick flag 2 3)",
            fun n -> if n = 7 then 1 else 2 );
          (* A fold whose step selects with a Boolean helper. *)
          ( "sum : N.Nat → N.Nat\n\
             sum N.zero = 0\n\
             sum (N.suc k) = N._+_ (pick (even k) k 0) (sum k)\n" ^ main "sum x",
            fun n ->
              let total = ref 0 in
              for k = 0 to n - 1 do
                if k mod 2 = 0 then total := !total + k
              done;
              !total );
          (* A tail loop carrying a Boolean argument. *)
          ( "count : Bool → N.Nat → N.Nat → N.Nat\n\
             count b a N.zero = pick b a 0\n\
             count b a (N.suc n) = count (not b) (N.suc a) n\n"
            ^ main "count true 0 x",
            fun n -> if n mod 2 = 0 then n else 0 );
        ]);
  it "should return a Boolean word from a Nat → Bool entry" (fun () ->
      let body =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n
main : N.Nat → Bool
main n = even n
|}
      in
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      assert_eq ~expected:(Ok Nat_jit.Boolean) (Nat_jit.kind checked ~entry);
      both body (fun code ->
          assert_eq
            ~expected:
              (Ok (Array.init 64 (fun n -> if n mod 2 = 0 then 1 else 0)))
            (Nat_jit.batch code (Array.init 64 Fun.id));
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 8193);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 8194));
      let natural = check (main "x") in
      assert_eq ~expected:(Ok Nat_jit.Natural)
        (Nat_jit.kind natural ~entry:(Check.Hir.global_count natural - 1));
      let other =
        check "data T : Set where\n  t : T\nmain : N.Nat → T\nmain _ = t\n"
      in
      let entry = Check.Hir.global_count other - 1 in
      require (Result.is_error (Nat_jit.kind other ~entry)) "accepted Nat → T";
      require
        (Result.is_error (Nat_jit.prepare other ~entry))
        "prepared Nat → T");
  it "should admit transparent aliases in unary entry signatures" (fun () ->
      let aliases = {|Word : Set
Word = N.Nat

Result : Set
Result = Word
|} in
      let check_entry body expected_kind expected =
        let checked = check (aliases ^ body) in
        let entry = Check.Hir.global_count checked - 1 in
        assert_eq ~expected:(Ok expected_kind) (Nat_jit.kind checked ~entry);
        List.iter
          (fun native ->
            let code = Result.get_ok (Nat_jit.prepare ~native checked ~entry) in
            assert_eq ~expected:(Ok expected) (Nat_jit.batch code [| 0; 2; 7 |]))
          [ false; true ];
        require
          (Result.is_ok (Nat_jit.object_code ~max_bytes:max_int checked ~entry))
          "could not emit the aliased entry as an object"
      in
      check_entry {|main : Word → Result
main n = N.suc n
|} Nat_jit.Natural
        [| 1; 3; 8 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

main : Word → Flag
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |];
      check_entry
        {|Operation : Set
Operation = Word → Result

Entry : Set
Entry = Operation

main : Entry
main n = N.suc (N.suc n)
|}
        Nat_jit.Natural [| 2; 4; 9 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

Operation : Set
Operation = Word → Flag

main : Operation
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |];
      check_entry
        {|Ty : Set → Set
Ty A = A

main : Ty N.Nat → Ty Word
main n = N.suc n
|}
        Nat_jit.Natural [| 1; 3; 8 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Unary : Set → Set → Set
Unary A B = A → B

main : Unary Word Bool
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |]);
  it "should preserve opaque unary entry types" (fun () ->
      let checked =
        check
          {|abstract
  Hidden : Set
  Hidden = N.Nat

main : Hidden → Hidden
main n = n
|}
      in
      let entry = Check.Hir.global_count checked - 1 in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry
                "entry must return the checked builtin natural type"))
        (Nat_jit.kind checked ~entry));
  it "should refuse opaque, implicit, and dependent unary signatures" (fun () ->
      List.iter
        (fun body ->
          let checked = check body in
          let entry = Check.Hir.global_count checked - 1 in
          assert_eq
            ~expected:
              (Error
                 (Scalar.Unsupported_entry
                    "expected an explicit Nat → Nat or Nat → Bool entry"))
            (Nat_jit.kind checked ~entry))
        [
          {|abstract
  Hidden : Set
  Hidden = N.Nat → N.Nat

  identity : Hidden
  identity n = n

main : Hidden
main = identity
|};
          {|Implicit : Set
Implicit = {n : N.Nat} → N.Nat

main : Implicit
main {n} = n
|};
          {|abstract
  Hidden : Set → Set
  Hidden A = A → A

  identity : Hidden N.Nat
  identity n = n

main : Hidden N.Nat
main = identity
|};
          {|Implicit : Set → Set
Implicit A = {x : A} → A

main : Implicit N.Nat
main {n} = n
|};
          {|open import Agda.Builtin.Bool using (Bool; true)

Result : N.Nat → Set
Result N.zero = N.Nat
Result (N.suc _) = Bool

main : (n : N.Nat) → Result n
main N.zero = 0
main (N.suc _) = true
|};
        ]);
  it "should bound signature reduction and restore the checker's fuel"
    (fun () ->
      let checked =
        check
          {|Iterate : N.Nat → Set → Set
Iterate N.zero A = A
Iterate (N.suc n) A = Iterate n A

Word : Set
Word = Iterate 750 N.Nat

Entry : Set
Entry = Word → Word

small : Entry
small n = N.suc n

main : Iterate 2048 (N.Nat → N.Nat)
main n = N.suc n
|}
      in
      let entry = Check.Hir.global_count checked - 1 in
      let fuel = Check.remaining_steps checked in
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Nat_jit.kind checked ~entry);
      assert_eq ~expected:fuel (Check.remaining_steps checked);
      assert_eq ~expected:(Ok Nat_jit.Natural)
        (Nat_jit.kind checked ~entry:(entry - 1));
      assert_eq ~expected:fuel (Check.remaining_steps checked));
  it "should lower small records to tuples of words" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public using (fst; snd)
record Tagged : Set where
  constructor tag
  field
    flag : Bool
    pair : Pair
open Tagged public using (flag; pair)
origin : Pair
origin = 0 , 0
divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9
swap : Pair → Pair
swap (a , b) = b , a
-- Both arms return a record.
order : N.Nat → Pair
order N.zero = origin
order (N.suc k) = swap (divmod (N.suc k))
pick : Bool → Pair → Pair → Pair
pick true p q = p
pick false p q = q
classify : N.Nat → Tagged
classify n = tag (N._<_ n 50) (pick (N._<_ n 50) (n , 1) (swap (divmod n)))
sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (snd (divmod k)) (sum k)
|}
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                match Nat_jit.call code n with
                | Ok v when v = reference n -> ()
                | Ok v ->
                    Test.failf "%s at %d (size %d): %d <> %d" body n
                      (Nat_jit.code_size code) v (reference n)
                | Error _ -> Test.failf "%s at %d: error" body n
              done))
        [
          ( main "N._+_ (fst (swap (divmod x))) (N._*_ (snd (divmod x)) 100)",
            fun n -> n mod 10 * 101 );
          ( main "N._+_ (fst (order x)) (N._*_ (snd (order x)) 1000)",
            fun n -> if n = 0 then 0 else (n mod 10) + (n / 10 * 1000) );
          ( main
              "N._+_ (fst (pair (classify x))) (N._*_ (snd (pair (classify \
               x))) 1000)",
            fun n -> if n < 50 then n + 1000 else (n mod 10) + (n / 10 * 1000)
          );
          ( main "sum x",
            fun n ->
              let t = ref 0 in
              for k = 0 to n - 1 do
                t := !t + (k mod 10)
              done;
              !t );
        ];
      (* Loops carry record arguments as words (decision 1324). *)
      let fibonacci n =
        let rec go a b k = if k = 0 then a else go b (a + b) (k - 1) in
        go 0 1 n
      in
      List.iter
        (fun (body, reference, limit) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to limit do
                match Nat_jit.call code n with
                | Ok v when v = reference n -> ()
                | Ok v ->
                    Test.failf "%s at %d (size %d): %d <> %d" body n
                      (Nat_jit.code_size code) v (reference n)
                | Error _ ->
                    Test.failf "%s at %d (size %d): error" body n
                      (Nat_jit.code_size code)
              done))
        [
          ( "fib : Pair → N.Nat → N.Nat\n\
             fib (a , b) N.zero = a\n\
             fib (a , b) (N.suc n) = fib (b , N._+_ a b) n\n"
            ^ main "fib (0 , 1) x",
            fibonacci,
            89 );
          (* A nested record with a Boolean word, rebuilt every iteration. *)
          ( "flip : Bool → Bool\n\
             flip true = false\n\
             flip false = true\n\
             weight : Bool → N.Nat\n\
             weight true = 1000\n\
             weight false = 0\n\
             walk : Tagged → N.Nat → N.Nat\n\
             walk (tag f p) N.zero = N._+_ (fst p) (weight f)\n\
             walk (tag f p) (N.suc n) = walk (tag (flip f) (swap p)) n\n"
            ^ main "walk (tag true (x , 7)) x",
            (fun n -> if n mod 2 = 0 then n + 1000 else 7),
            300 );
          (* A tail loop returning a record from either of two base cases. *)
          ( "settle : N.Nat → N.Nat → Pair\n\
             settle a N.zero = a , 0\n\
             settle a (N.suc N.zero) = 0 , a\n\
             settle a (N.suc (N.suc n)) = settle (N.suc a) n\n"
            ^ main "N._+_ (fst (settle 0 x)) (N._*_ (snd (settle 0 x)) 1000)",
            (fun n -> if n mod 2 = 0 then n / 2 else n / 2 * 1000),
            300 );
          (* A nested record result with a Boolean word. *)
          ( "flip : Bool → Bool\n\
             flip true = false\n\
             flip false = true\n\
             parity : Bool → N.Nat → N.Nat → Tagged\n\
             parity b a N.zero = tag b (a , N.suc a)\n\
             parity b a (N.suc n) = parity (flip b) (N.suc a) n\n\
             bonus : Bool → N.Nat\n\
             bonus true = 1000\n\
             bonus false = 0\n"
            ^ main
                "N._+_ (bonus (flag (parity true 0 x))) (snd (pair (parity \
                 true 0 x)))",
            (fun n -> (if n mod 2 = 0 then 1000 else 0) + n + 1),
            300 );
          (* A fixed record parameter in a primitive recursion. *)
          ( "scaled : Pair → N.Nat → N.Nat\n\
             scaled p N.zero = snd p\n\
             scaled p (N.suc k) = N._+_ (fst p) (scaled p k)\n"
            ^ main "scaled (3 , x) x",
            (fun n -> n + (3 * n)),
            300 );
        ];
      both
        (prelude
       ^ "walk : N.Nat → Pair\n\
          walk N.zero = 7 , 11\n\
          walk (N.suc n) = swap (walk n)\n" ^ main "fst (walk x)")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 7; 11; 7; 11; 7 |])
            (Nat_jit.batch code [| 0; 1; 2; 4095; 4096 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097)));
  let pair =
    {|record Pair : Set where
  constructor mk
  field
    lo hi : N.Nat

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 10 (Pair.lo p)) (Pair.hi p)
|}
  in
  it "should keep a nested Boolean and both previous words in a fold" (fun () ->
      both
        (pair
       ^ {|import Agda.Builtin.Bool as B
record State : Set where
  constructor tagged
  field
    flip : B.Bool
    item : Pair

advance : State → State
advance (tagged B.true (mk a b)) = tagged B.false (mk b (N.suc a))
advance (tagged B.false (mk a b)) = tagged B.true (mk b a)

step : N.Nat → State
step N.zero = tagged B.true (mk 0 3)
step (N.suc k) = advance (step k)
|}
        ^ main "encode (State.item (step x))")
        (fun code ->
          for n = 0 to 120 do
            let expected =
              if n mod 2 = 0 then (10 * (n / 2)) + 3 else 31 + (n / 2)
            in
            assert_eq ~expected:(Ok expected) (Nat_jit.call code n)
          done));
  it "should preserve the seed and step budgets of a guarded record fold"
    (fun () ->
      both
        (pair ^ count
       ^ {|walk : N.Nat → Pair
walk N.zero = mk (count 1) 7
walk (N.suc k) = mk (Pair.hi (walk k)) (Pair.lo (walk k))

main : N.Nat → N.Nat
main N.zero = 99
main (N.suc k) = encode (walk k)
|}
        )
        (fun code ->
          assert_eq
            ~expected:(Ok [| 71; 99; 17; 71 |])
            (Nat_jit.batch code [| 4096; 0; 1; 2 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097);
          assert_eq ~expected:(Ok 99) (Nat_jit.call code 0)));
  it "should skip a failing record seed only when the caller skips the fold"
    (fun () ->
      both
        (pair
        ^ Printf.sprintf
            {|walk : N.Nat → Pair
walk N.zero = mk 5 (N.suc %d)
walk (N.suc k) = mk (Pair.hi (walk k)) 1

main : N.Nat → N.Nat
main N.zero = 19
main (N.suc k) = Pair.lo (walk k)
|}
            max_int)
        (fun code ->
          assert_eq ~expected:(Ok 19) (Nat_jit.call code 0);
          List.iter
            (fun n ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code n))
            [ 1; 2; 3 ]));
  it "should reject a rolling pair of record answers" (fun () ->
      match
        prepare true
          (pair
         ^ {|walk : N.Nat → Pair
walk N.zero = mk 1 2
walk (N.suc N.zero) = mk 3 4
walk (N.suc (N.suc k)) = mk (Pair.lo (walk k)) (Pair.hi (walk (N.suc k)))
|}
         ^ main "encode (walk x)")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a two-seed record fold");
  it "should substitute record parameters in Σ and products" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
divmod : N.Nat → Σ N.Nat (λ _ → N.Nat)
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9
walk : N.Nat → N.Nat × (N.Nat × Bool) → N.Nat × (N.Nat × Bool)
walk N.zero p = p
walk (N.suc n) (a , (b , c)) = walk n (b , (N.suc a , c))
bonus : Bool → N.Nat
bonus true = 1000000
bonus false = 0
|}
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          ( main "N._+_ (fst (divmod x)) (N._*_ (snd (divmod x)) 1000)",
            fun n -> (n / 10) + (n mod 10 * 1000) );
          ( main
              "N._+_ (fst (walk x (0 , (7 , true)))) (N._+_ (N._*_ (fst (snd \
               (walk x (0 , (7 , true))))) 1000) (bonus (snd (snd (walk x (0 , \
               (7 , true)))))))",
            fun n ->
              let a = ref 0 and b = ref 7 in
              for _ = 1 to n do
                let next = !b in
                b := !a + 1;
                a := next
              done;
              !a + (!b * 1000) + 1000000 );
        ];
      (* A second field whose type depends on the first is still a word,
         a natural or a Boolean, so the pair is two words. *)
      both
        (prelude
       ^ "T : N.Nat → Set\n\
          T N.zero = N.Nat\n\
          T (N.suc _) = Bool\n\
          pack : N.Nat → Σ N.Nat T\n\
          pack N.zero = 0 , 1\n\
          pack (N.suc n) = N.suc n , true\n" ^ main "fst (pack x)")
        (fun code ->
          assert_eq ~expected:(Ok [| 0; 3 |]) (Nat_jit.batch code [| 0; 3 |])));
  it "should split on a Boolean inside a primitive recursion" (fun () ->
      let prelude =
        "open import Agda.Builtin.Bool using (Bool; true; false)\n"
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (* The step splits on the fixed Boolean. *)
          ( "f : Bool → N.Nat → N.Nat\n\
             f b N.zero = 0\n\
             f true (N.suc k) = N._+_ (N.suc k) (f true k)\n\
             f false (N.suc k) = N._+_ 2 (f false k)\n"
            ^ main "N._+_ (f true x) (N._*_ (f false x) 1000000)",
            fun n -> (n * (n + 1) / 2) + (2 * n * 1000000) );
          (* The seed splits as well. *)
          ( "g : Bool → N.Nat → N.Nat\n\
             g true N.zero = 7\n\
             g false N.zero = 9\n\
             g true (N.suc k) = N.suc (g true k)\n\
             g false (N.suc k) = N._+_ 3 (g false k)\n"
            ^ main "N._+_ (g true x) (N._*_ (g false x) 100000)",
            fun n -> 7 + n + ((9 + (3 * n)) * 100000) );
        ];
      (* A recursive call passing the other constructor changes the
         parameter, which the fold does not support. *)
      match
        prepare true
          (prelude
         ^ "h : Bool → N.Nat → N.Nat\n\
            h b N.zero = 0\n\
            h true (N.suc k) = N.suc (h false k)\n\
            h false (N.suc k) = h true k\n" ^ main "h true x")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a changing Boolean parameter");
  it "should lower enumerations to odd words" (fun () ->
      let prelude =
        {|data Light : Set where
  red amber green : Light
next : Light → Light
next red = green
next green = amber
next amber = red
duration : Light → N.Nat
duration red = 30
duration amber = 5
duration green = 25
-- The last arm takes the remaining word.
data Two : Set where
  one two : Two
weight : Two → N.Nat
weight one = 1
weight two = 2
pick : N.Nat → Two
pick N.zero = one
pick (N.suc _) = two
cycle : Light → N.Nat → N.Nat → N.Nat
cycle l acc N.zero = N._+_ acc (duration l)
cycle l acc (N.suc n) = cycle (next l) (N._+_ acc (duration l)) n
|}
      in
      let light n =
        let durations = [| 30; 25; 5 |] in
        let total = ref 0 in
        for k = 0 to n - 1 do
          total := !total + durations.(k mod 3)
        done;
        !total + durations.(n mod 3)
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (main "cycle red 0 x", light);
          ( main "N._+_ (weight (pick x)) (duration (next (next red)))",
            fun n -> (if n = 0 then 1 else 2) + 5 );
        ];
      (* A fold over a list spine needs the explicit stack of decision
         1338's third slice. *)
      match
        prepare true
          (prelude
         ^ "data L : Set where\n\
           \  nil : L\n\
           \  cons : N.Nat → L → L\n\
            size : L → N.Nat\n\
            size nil = 0\n\
            size (cons _ l) = N.suc (size l)\n" ^ main "size (cons x nil)")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a constructor with fields");
  it "should allocate data in an arena and walk it in loops" (fun () ->
      let prelude =
        {|open import Agda.Builtin.List using (List; []; _∷_)
build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)
total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs
-- Only the arm of an odd element allocates.
keep : N.Nat → N.Nat → List N.Nat → List N.Nat
keep N.zero x acc = acc
keep (N.suc _) x acc = x ∷ acc
odds : List N.Nat → List N.Nat → List N.Nat
odds acc [] = acc
odds acc (x ∷ xs) = odds (keep (N.mod-helper 0 1 x 1) x acc) xs
length : N.Nat → List N.Nat → N.Nat
length acc [] = acc
length acc (_ ∷ xs) = length (N.suc acc) xs
data Shape : Set where
  point : Shape
  square : N.Nat → Shape
  box : N.Nat → N.Nat → Shape
area : Shape → N.Nat
area point = 0
area (square s) = N._*_ s s
area (box w h) = N._*_ w h
shape : N.Nat → Shape
shape N.zero = point
shape (N.suc N.zero) = square 7
shape (N.suc (N.suc k)) = box k 3
|}
      in
      let checked body = prelude ^ body in
      List.iter
        (fun (body, reference, limit) ->
          both (checked body) (fun code ->
              for n = 0 to limit do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done;
              require
                (Result.is_ok (Nat_jit.batch code (Array.init 64 Fun.id)))
                "batch over one arena"))
        [
          (main "total 0 (build x [])", (fun n -> n * (n - 1) / 2), 2000);
          (main "length 0 (odds [] (build x []))", (fun n -> n / 2), 1300);
          ( main "area (shape x)",
            (fun n -> if n = 0 then 0 else if n = 1 then 49 else (n - 2) * 3),
            300 );
        ];
      (* A small arena runs out on the selected path, in both evaluators. *)
      let program native =
        let source = check (checked (main "total 0 (build x [])")) in
        Result.get_ok
          (Nat_jit.prepare ~native ~arena:1024 source
             ~entry:(Check.Hir.global_count source - 1))
      in
      List.iter
        (fun native ->
          let code = program native in
          assert_eq ~expected:(Ok 435) (Nat_jit.call code 30);
          assert_eq ~expected:(Error (Scalar.Limit "natural arena exhausted"))
            (Nat_jit.call code 100))
        [ false; true ];
      require
        (Result.is_error
           (Nat_jit.prepare ~arena:1000
              (check (main "x"))
              ~entry:(Check.Hir.global_count (check (main "x")) - 1)))
        "accepted an arena that is not a power of two");
  it "should carry 63 loop words alongside fuel and the arena top" (fun () ->
      let fields = List.init 61 (fun i -> "a" ^ string_of_int i) in
      let formals = String.concat " " fields in
      let types = String.concat "" (List.map (fun _ -> "N.Nat → ") fields) in
      let arguments = String.concat " " ("7" :: List.init 60 (fun _ -> "0")) in
      let body =
        Printf.sprintf
          {|data Box : Set where
  box : N.Nat → Box

unbox : Box → N.Nat
unbox (box n) = n

loop : N.Nat → %sBox → N.Nat
loop N.zero %s b = N._+_ a0 (unbox b)
loop (N.suc k) %s b = loop k %s (box (N.suc k))
|}
          types formals formals formals
        ^ main ("loop x " ^ arguments ^ " (box 0)")
      in
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let run native =
        let code =
          Result.get_ok (Nat_jit.prepare ~native ~arena:128 checked ~entry)
        in
        assert_eq
          ~expected:(Ok [| 7; 8; 8 |])
          (Nat_jit.batch code [| 0; 1; 4 |]);
        assert_eq ~expected:(Error (Scalar.Limit "natural arena exhausted"))
          (Nat_jit.call code 20);
        Nat_jit.code_size code > 0
      in
      assert_eq ~expected:false (run false);
      let identity = Result.get_ok (prepare true (main "x")) in
      assert_eq ~expected:(Nat_jit.code_size identity > 0) (run true);
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the wide-loop object");
  it "should compile eight wide loops with one shared fuel budget" (fun () ->
      let fields = List.init 62 (fun i -> "a" ^ string_of_int i) in
      let arguments = String.concat " " ("x" :: List.init 61 (fun _ -> "0")) in
      let state = ref ("state " ^ arguments) in
      for _ = 1 to 8 do
        state := "keep x (" ^ !state ^ ")"
      done;
      let body =
        Printf.sprintf
          {|record State : Set where
  constructor state
  field %s : N.Nat

keep : N.Nat → State → State
keep N.zero r = r
keep (N.suc k) r = keep k r

|}
          (String.concat " " fields)
        ^ main ("State.a0 (" ^ !state ^ ")")
      in
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      let run native =
        let code =
          match Nat_jit.prepare ~native checked ~entry with
          | Ok code -> code
          | Error
              ( Scalar.Unsupported_entry message
              | Limit message
              | Backend_error message ) ->
              Test.fail message
        in
        let inputs = [| 0; 1; 5; 512 |] in
        assert_eq ~expected:(Ok inputs) (Nat_jit.batch code inputs);
        assert_eq
          ~expected:(Error (Scalar.Limit "natural recursion budget exhausted"))
          (Nat_jit.batch code [| 0; 513 |]);
        Nat_jit.code_size code > 0
      in
      assert_eq ~expected:false (run false);
      let identity = Result.get_ok (prepare true (main "x")) in
      assert_eq ~expected:(Nat_jit.code_size identity > 0) (run true);
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the eight-loop object");
  it "should emit a wide branch schedule with the object input guard" (fun () ->
      let fields = List.init 28 (fun i -> "f" ^ string_of_int i) in
      let pack first =
        "pack " ^ String.concat " " (first :: List.init 27 (fun _ -> "0"))
      in
      let state = ref "a" in
      for _ = 1 to 7 do
        state := "choose n false (" ^ !state ^ ") b"
      done;
      let checked =
        check
          (Printf.sprintf
             {|open import Agda.Builtin.Bool using (Bool; false; true)

record State : Set where
  constructor pack
  field %s : N.Nat

choose : N.Nat → Bool → State → State → State
choose N.zero q a b = a
choose (N.suc k) false a b = choose k true b a
choose (N.suc k) true a b = choose k false a b

walk : N.Nat → State → State → State
walk n a b = %s

|}
             (String.concat " " fields) !state
          ^ main ("State.f0 (walk x (" ^ pack "x" ^ ") (" ^ pack "42" ^ "))"))
      in
      let entry = Check.Hir.global_count checked - 1 in
      List.iter
        (fun native ->
          let code = Result.get_ok (Nat_jit.prepare ~native checked ~entry) in
          assert_eq
            ~expected:(Ok [| 0; 42; 42; 3; 4; 42 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 4; 585 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.batch code [| 0; 586 |]))
        [ false; true ];
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the guarded object");
  it "should select all 63 state words across eight tail loops" (fun () ->
      let fields = List.init 30 (fun i -> "f" ^ string_of_int i) in
      let pack first =
        "pack " ^ String.concat " " (first :: List.init 29 (fun _ -> "0"))
      in
      let state = ref "a" in
      for _ = 1 to 8 do
        state := "choose n false 0 (" ^ !state ^ ") b"
      done;
      let checked =
        check
          (Printf.sprintf
             {|open import Agda.Builtin.Bool using (Bool; false; true)

record State : Set where
  constructor pack
  field %s : N.Nat

choose : N.Nat → Bool → N.Nat → State → State → State
choose N.zero q count a b = a
choose (N.suc k) false count a b = choose k true (N.suc count) b a
choose (N.suc k) true count a b = choose k false count a b

walk : N.Nat → State → State → State
walk n a b = %s

|}
             (String.concat " " fields) !state
          ^ main ("State.f0 (walk x (" ^ pack "x" ^ ") (" ^ pack "42" ^ "))"))
      in
      let entry = Check.Hir.global_count checked - 1 in
      List.iter
        (fun native ->
          let code =
            match Nat_jit.prepare ~native checked ~entry with
            | Ok code -> code
            | Error
                ( Scalar.Unsupported_entry message
                | Limit message
                | Backend_error message ) ->
                Test.fail message
          in
          assert_eq
            ~expected:(Ok [| 0; 42; 42; 3; 4; 512 |])
            (Nat_jit.batch code [| 0; 1; 2; 3; 4; 512 |]);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.batch code [| 0; 513 |]))
        [ false; true ];
      let object_code = Nat_jit.object_code ~max_bytes:max_int checked ~entry in
      require (Result.is_ok object_code) "could not emit the full-width object");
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
            (Nat_jit.batch code (Array.sub inputs 0 4096));
          assert_eq ~expected:(Ok expected.(4096)) (Nat_jit.call code 4096);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 4097)));
  it "should reject unrepresented functions before publishing code" (fun () ->
      List.iter
        (fun body ->
          match prepare true body with
          | Error (Scalar.Unsupported_entry _) -> ()
          | _ -> Test.fail ("unexpected runtime entry in " ^ body))
        [
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N._+_ (move (N.suc a) k) (move a k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N._+_ (move (N.suc (N.suc a)) k) (move (N._+_ a 3) k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (N._+_ a k) k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (N._*_ a 3) k)
|}
          ^ main "move 0 x";
          {|add : N.Nat → N.Nat → N.Nat
add a b = N._-_ a b
move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (add a 2) k)
|}
          ^ main "move 0 x";
          {|copy : N.Nat → N.Nat → N.Nat → N.Nat
copy a b N.zero = a
copy a b (N.suc k) = N.suc (copy (N.suc b) b k)
|}
          ^ main "copy x x x";
          "swap : N.Nat → N.Nat → N.Nat → N.Nat\n\
           swap a N.zero b = a\n\
           swap a (N.suc k) b = N.suc (swap b k a)\n" ^ main "swap 1 x 2";
          {|shift : N.Nat → N.Nat → N.Nat
shift a N.zero = a
shift a (N.suc N.zero) = a
shift a (N.suc (N.suc k)) = N._+_ (shift (N.suc a) k) (shift a (N.suc k))
|}
          ^ main "shift 0 x";
          "postulate main : N.Nat → N.Nat\n";
          "postulate op : N.Nat → N.Nat → N.Nat\n\
           main : N.Nat → N.Nat\n\
           main = op 5\n";
          "{-# NON_TERMINATING #-}\nmain : N.Nat → N.Nat\nmain = main\n";
          "main : N.Nat\nmain = 0\n";
          "main : {x : N.Nat} → N.Nat\nmain {x} = x\n";
          "{-# NON_TERMINATING #-}\n\
           main : N.Nat → N.Nat\n\
           main N.zero = 0\n\
           main (N.suc x) = N.suc (main (N.suc x))\n";
          "{-# NON_TERMINATING #-}\n\
           main : N.Nat → N.Nat\n\
           main N.zero = main 0\n\
           main (N.suc x) = N.suc (main x)\n";
          "{-# NON_TERMINATING #-}\nmain : N.Nat → N.Nat\nmain n = main n\n";
          "postulate unknown : N.Nat\n\
           main : N.Nat → N.Nat\n\
           main N.zero = 0\n\
           main (N.suc _) = unknown\n";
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
      both (aliases 254) (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 77));
      assert_eq ~expected:(Error Scalar.visit_limit)
        (prepare true (aliases 255)))
