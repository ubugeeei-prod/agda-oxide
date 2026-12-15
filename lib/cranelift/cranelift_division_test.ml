let describe, require, assert_eq = Test.(describe, require, assert_eq)

let run () =
  describe "cranelift division" @@ fun it ->
  let run_object, equal_word, check_linked_words, not_equal =
    Cranelift_support_test.
      (run_object, equal_word, check_linked_words, not_equal)
  in
  it "should divide unsigned words totally, including by zero" (fun () ->
      check_linked_words ~difference:not_equal
        [
          ((Cranelift.Unsigned_div, 13, 5), 2);
          ((Cranelift.Unsigned_rem, 13, 5), 3);
          ((Cranelift.Unsigned_div, 13, 0), 0);
          ((Cranelift.Unsigned_rem, 13, 0), 13);
          ((Cranelift.Unsigned_div, -2, -1), 0);
          ((Cranelift.Unsigned_rem, -2, -1), -2);
        ]
        (fun body (operation, left, right) ->
          Cranelift.binary body operation
            (Cranelift.iconst body left)
            (Cranelift.iconst body right)));
  let divide divisor =
    let owner = Cranelift.create () in
    let entry = Cranelift.declare owner ~parameters:1 in
    let block, input = Cranelift.block entry ~parameters:1 in
    let divisor =
      match divisor with
      | Some d -> Cranelift.iconst block d
      | None -> input.(0)
    in
    let quotient =
      Cranelift.binary block Cranelift.Unsigned_div input.(0) divisor
    in
    let remainder =
      Cranelift.binary block Cranelift.Unsigned_rem input.(0) divisor
    in
    let scaled =
      Cranelift.binary block Cranelift.Mul quotient
        (Cranelift.iconst block 1000)
    in
    Cranelift.return block
      (Cranelift.binary block Cranelift.Add scaled remainder);
    (owner, entry)
  in
  it "should map division by a constant without a trap site" (fun () ->
      let owner, entry = divide (Some 7) in
      match Cranelift.unary owner ~entry with
      | None -> ()
      | Some code ->
          List.iter
            (fun n ->
              assert_eq
                ~expected:((n / 7 * 1000) + (n mod 7))
                (Cranelift.invoke_unary code n))
            [ 0; 6; 7; 50; max_int ]);
  it "should map division by a runtime divisor without a trap site" (fun () ->
      let owner, entry = divide None in
      require
        (String.length (Cranelift.unary_object owner ~entry) > 64)
        "empty unary object";
      match Cranelift.unary owner ~entry with
      | None -> ()
      | Some code ->
          (* The input divides itself: quotient one, remainder zero. *)
          List.iter
            (fun n ->
              assert_eq
                ~expected:(if n = 0 then 0 else 1000)
                (Cranelift.invoke_unary code n))
            [ 0; 1; 7; max_int ]);
  it "should divide runtime words exactly, including the top bit" (fun () ->
      let words =
        [
          0L;
          1L;
          2L;
          3L;
          7L;
          10L;
          4611686018427387904L;
          Int64.max_int;
          Int64.min_int;
          -2L;
          -1L;
        ]
      in
      List.iter
        (fun (operation, reference) ->
          (* The callee sees runtime operands. The entry counts the pairs
             whose result differs from the reference. *)
          let module_ = Cranelift.create () in
          let divide = Cranelift.declare module_ ~parameters:2 in
          let entry = Cranelift.declare module_ ~parameters:0 in
          let body, args = Cranelift.block divide ~parameters:2 in
          Cranelift.return body
            (Cranelift.binary body operation args.(0) args.(1));
          let body, _ = Cranelift.block entry ~parameters:0 in
          (* Commands carry OCaml ints. Double the high 63 bits to form
             any 64-bit word. *)
          let word w =
            let half =
              Cranelift.iconst body (Int64.to_int (Int64.shift_right w 1))
            in
            let doubled = Cranelift.binary body Cranelift.Add half half in
            Cranelift.binary body Cranelift.Add doubled
              (Cranelift.iconst body (Int64.to_int (Int64.logand w 1L)))
          in
          let mismatches =
            List.fold_left
              (fun count (left, right) ->
                let actual =
                  Cranelift.call body divide [| word left; word right |]
                in
                let differs =
                  Cranelift.compare body Cranelift.Not_equal actual
                    (word (reference left right))
                in
                Cranelift.binary body Cranelift.Add count differs)
              (Cranelift.iconst body 0)
              (List.concat_map
                 (fun left -> List.map (fun right -> (left, right)) words)
                 words)
          in
          Cranelift.return body mismatches;
          equal_word ~expected:0 (run_object module_ ~entry))
        [
          ( Cranelift.Unsigned_div,
            fun x y -> if y = 0L then 0L else Int64.unsigned_div x y );
          ( Cranelift.Unsigned_rem,
            fun x y -> if y = 0L then x else Int64.unsigned_rem x y );
        ]);
  let range = 1 lsl 62 in
  it "should divide naturals exactly from a floating estimate" (fun () ->
      let dividends =
        [
          0;
          1;
          2;
          7;
          (1 lsl 53) - 1;
          1 lsl 53;
          (1 lsl 53) + 1;
          max_int / 3;
          max_int - 1;
          max_int;
        ]
      in
      let divisors =
        [
          1;
          2;
          3;
          7;
          1 lsl 31;
          (1 lsl 53) + 1;
          max_int / 3;
          max_int - 1;
          max_int;
          range;
        ]
      in
      List.iter
        (fun (operation, reference) ->
          let module_ = Cranelift.create () in
          let divide = Cranelift.declare module_ ~parameters:2 in
          let entry = Cranelift.declare module_ ~parameters:0 in
          let body, args = Cranelift.block divide ~parameters:2 in
          Cranelift.return body
            (Cranelift.binary body operation args.(0) args.(1));
          let body, _ = Cranelift.block entry ~parameters:0 in
          (* The divisor 2^62 is one more than the largest command word. *)
          let word n =
            if n = range then
              Cranelift.binary body Cranelift.Add
                (Cranelift.iconst body max_int)
                (Cranelift.iconst body 1)
            else Cranelift.iconst body n
          in
          let pairs =
            List.concat_map
              (fun x ->
                List.map (fun d -> (x, d)) (divisors @ [ x; x + 1; x - 1 ]))
              dividends
            |> List.filter (fun (_, d) -> d >= 1 && d <= range)
          in
          let mismatches =
            List.fold_left
              (fun count (x, d) ->
                let actual = Cranelift.call body divide [| word x; word d |] in
                let expected =
                  if d = range then reference x None else reference x (Some d)
                in
                let differs =
                  Cranelift.compare body Cranelift.Not_equal actual
                    (Cranelift.iconst body expected)
                in
                Cranelift.binary body Cranelift.Add count differs)
              (Cranelift.iconst body 0) pairs
          in
          Cranelift.return body mismatches;
          equal_word ~expected:0 (run_object module_ ~entry))
        [
          ( Cranelift.Natural_div,
            fun x -> function Some d -> x / d | None -> 0 );
          ( Cranelift.Natural_rem,
            fun x -> function Some d -> x mod d | None -> x );
        ]);
  it "should agree with integer division across pseudo-random naturals"
    (fun () ->
      (* The divisor is the high word of the dividend times a constant,
         plus one. The third mapping returns that divisor itself. *)
      let mapped operation =
        let owner = Cranelift.create () in
        let entry = Cranelift.declare owner ~parameters:1 in
        let block, input = Cranelift.block entry ~parameters:1 in
        let x = input.(0) in
        let high =
          Cranelift.binary block Cranelift.Unsigned_mul_high x
            (Cranelift.iconst block 0x2e8b_a2e8_ba2e_8ba3)
        in
        let d =
          Cranelift.binary block Cranelift.Add high (Cranelift.iconst block 1)
        in
        Cranelift.return block
          (match operation with
          | Some operation -> Cranelift.binary block operation x d
          | None -> d);
        Cranelift.unary owner ~entry
      in
      match
        ( mapped (Some Cranelift.Natural_div),
          mapped (Some Cranelift.Natural_rem),
          mapped None )
      with
      | Some quotient, Some remainder, Some divisor ->
          let state = ref 0x1234_5678_9abc in
          for _ = 1 to 200_000 do
            state := (!state * 0x5DEECE66D) + 11;
            (* Vary the magnitude so every bit length occurs. *)
            let x = (!state lsr 1) land max_int in
            let x = x lsr ((!state lsr 7) land 63) in
            let d = Cranelift.invoke_unary divisor x in
            require (d >= 1 && d <= x + 1) "divisor out of range";
            assert_eq ~expected:(x / d) (Cranelift.invoke_unary quotient x);
            assert_eq ~expected:(x mod d) (Cranelift.invoke_unary remainder x)
          done
      | _ -> ());
  it "should divide every boundary class of natural operands exactly" (fun () ->
      (* Divisors and quotients next to each power of two, with the
         smallest, next and largest remainders. These bound the rounding
         of the dividend, the divisor and their quotient. *)
      let near_powers =
        List.concat_map
          (fun k -> [ (1 lsl k) - 1; 1 lsl k; (1 lsl k) + 1 ])
          (List.init 62 Fun.id)
        @ [ max_int - 1; max_int ]
        |> List.filter (fun n -> n >= 1)
        |> List.sort_uniq compare
      in
      let pairs = ref 0 in
      List.iter
        (fun d ->
          let mapped operation =
            let owner = Cranelift.create () in
            let entry = Cranelift.declare owner ~parameters:1 in
            let block, input = Cranelift.block entry ~parameters:1 in
            Cranelift.return block
              (Cranelift.binary block operation input.(0)
                 (Cranelift.iconst block d));
            Cranelift.unary owner ~entry
          in
          match
            (mapped Cranelift.Natural_div, mapped Cranelift.Natural_rem)
          with
          | Some quotient, Some remainder ->
              List.iter
                (fun q ->
                  List.iter
                    (fun r ->
                      (* Keep x = q * d + r below 2^62. *)
                      if r < d && q <= (max_int - r) / d then (
                        let x = (q * d) + r in
                        incr pairs;
                        assert_eq ~expected:q
                          (Cranelift.invoke_unary quotient x);
                        assert_eq ~expected:r
                          (Cranelift.invoke_unary remainder x)))
                    [ 0; 1; d - 1 ])
                (0 :: near_powers)
          | _ -> ())
        near_powers;
      require (!pairs = 0 || !pairs > 30_000) "too few boundary pairs")
