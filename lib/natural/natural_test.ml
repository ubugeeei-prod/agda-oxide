let parse s = Option.get (Natural.of_digits ~radix:10 s)
let decimal = Natural.to_string
let wide s = Option.get (Nat128.of_digits ~radix:10 s)

let () =
  Test.describe "arbitrary-precision naturals" @@ fun it ->
  it "should parse the digits Nat128 parses and reject malformed ones"
    (fun () ->
      List.iter
        (fun s -> Test.assert_eq ~expected:None (Natural.of_digits ~radix:10 s))
        [ ""; "_"; "1_"; "_1"; "1__2"; "a"; "!" ];
      List.iter
        (fun radix ->
          Test.assert_eq ~expected:None (Natural.of_digits ~radix "2"))
        [ 1; 2; 17 ];
      Test.assert_eq ~expected:(Some "255")
        (Option.map decimal (Natural.of_digits ~radix:16 "f_F"));
      Test.assert_eq ~expected:(Some "10")
        (Option.map decimal (Natural.of_digits ~radix:2 "10_10"));
      Test.assert_eq ~expected:(Some "0")
        (Option.map decimal
           (Natural.of_digits ~radix:10 (String.make 10000 '0'))));
  it "should keep values past 2^128 that Nat128 refuses" (fun () ->
      let beyond = "340282366920938463463374607431768211456" in
      Test.assert_eq ~expected:None (Nat128.of_digits ~radix:10 beyond);
      Test.assert_eq ~expected:beyond (decimal (parse beyond));
      let square = Option.get (Natural.mul (parse beyond) (parse beyond)) in
      Test.assert_eq
        ~expected:
          "115792089237316195423570985008687907853269984665640564039457584007913129639936"
        (decimal square);
      Test.assert_eq
        ~expected:(Some (parse beyond, Natural.of_int 0))
        (Natural.div_mod square (parse beyond)));
  it "should agree with Nat128 on every operation below 2^128" (fun () ->
      let samples =
        [
          "0";
          "1";
          "255";
          "256";
          "4611686018427387903";
          "4611686018427387904";
          "18446744073709551615";
          "18446744073709551616";
          "123456789012345678901234567890";
          "340282366920938463463374607431768211455";
        ]
      in
      let narrow n = Nat128.to_string n and broad n = Natural.to_string n in
      List.iter
        (fun a ->
          List.iter
            (fun b ->
              let x = parse a and y = parse b in
              let p = wide a and q = wide b in
              Test.assert_eq
                ~expected:(compare (Nat128.compare p q) 0)
                (compare (Natural.compare x y) 0);
              Test.assert_eq
                ~expected:(narrow (Nat128.sub p q))
                (broad (Natural.sub x y));
              (match Nat128.add p q with
              | Some sum ->
                  Test.assert_eq ~expected:(narrow sum)
                    (broad (Option.get (Natural.add x y)))
              | None -> ());
              (match Nat128.mul p q with
              | Some product ->
                  Test.assert_eq ~expected:(narrow product)
                    (broad (Option.get (Natural.mul x y)))
              | None -> ());
              match (Nat128.div_mod p q, Natural.div_mod x y) with
              | None, None -> ()
              | Some (q1, r1), Some (q2, r2) ->
                  Test.assert_eq ~expected:(narrow q1) (broad q2);
                  Test.assert_eq ~expected:(narrow r1) (broad r2)
              | _ -> Test.failf "division by %s disagrees" b)
            samples;
          Test.assert_eq
            ~expected:(Nat128.to_int (wide a))
            (Natural.to_int (parse a));
          Test.assert_eq
            ~expected:(Nat128.low_word (wide a))
            (Natural.low_word (parse a)))
        samples);
  it "should satisfy the division equation for large operands" (fun () ->
      let x = parse (String.concat "" (List.init 12 (fun _ -> "9876543210")))
      and y = parse "12345678901234567890123" in
      match Natural.div_mod x y with
      | None -> Test.failf "unexpected zero divisor"
      | Some (q, r) ->
          Test.require (Natural.compare r y < 0) "remainder below divisor";
          let back =
            Option.get (Natural.add (Option.get (Natural.mul q y)) r)
          in
          Test.assert_eq ~expected:0 (Natural.compare back x));
  it "should keep one representation per number" (fun () ->
      let a = Option.get (Natural.add (parse "1") (parse "255")) in
      Test.assert_eq ~expected:(Natural.of_int 256) a;
      Test.assert_eq ~expected:(Natural.of_int 0)
        (Natural.sub (parse "5") (parse "9"));
      Test.assert_eq
        ~expected:(Natural.of_word ~high:1 ~low:0)
        (Natural.of_int (1 lsl 32));
      Test.assert_eq ~expected:(Natural.of_int 0)
        (Natural.of_word ~high:0 ~low:0));
  it "should carry through every byte and publish one representation" (fun () ->
      (* natural.agda proves Base.add-published and Base.canonical-unique:
         add writes the exact sum, published canonically within the bound.
         n bytes of 0xff plus one carry into byte n + 1, whatever n is. *)
      let hex = Natural.of_digits ~radix:16 in
      for bytes = 1 to 40 do
        let ones = Option.get (hex (String.make (2 * bytes) 'f')) in
        Test.assert_eq
          ~expected:(hex ("1" ^ String.make (2 * bytes) '0'))
          (Natural.add ones (Natural.of_int 1));
        Test.assert_eq ~expected:(Some ones)
          (Natural.add ones (Natural.of_int 0));
        (* Leading zero digits do not change the representation. *)
        Test.assert_eq ~expected:(Some ones)
          (hex ("000" ^ String.make (2 * bytes) 'f'))
      done;
      let top = Option.get (hex (String.make (2 * Natural.max_bytes) 'f')) in
      let below = Natural.sub top (Natural.of_int 1) in
      Test.assert_eq ~expected:(Some top) (Natural.add below (Natural.of_int 1)));
  it "should multiply with full carries and refuse early only past the bound"
    (fun () ->
      (* natural.agda proves Base.mul-loop-value and Base.mul-published: the
         rows are exact, and refusing when lx + ly - 1 > max_bytes loses no
         product that fits. *)
      let hex = Natural.of_digits ~radix:16 in
      let get = Option.get in
      for bytes = 1 to 30 do
        (* (256^n - 1)^2 + 2 (256^n - 1) + 1 = 256^(2n). *)
        let top = get (hex (String.make (2 * bytes) 'f')) in
        let square = get (Natural.mul top top) in
        Test.assert_eq
          ~expected:(hex ("1" ^ String.make (4 * bytes) '0'))
          (Natural.add
             (get (Natural.add square top))
             (get (Natural.add top (Natural.of_int 1))))
      done;
      let power bytes = get (hex ("1" ^ String.make (2 * (bytes - 1)) '0')) in
      (* Factors of lx and ly bytes whose product has exactly
         lx + ly - 1 = max_bytes bytes. *)
      let lx = Natural.max_bytes / 2 in
      let ly = Natural.max_bytes + 1 - lx in
      Test.assert_eq
        ~expected:(Some (power Natural.max_bytes))
        (Natural.mul (power lx) (power ly));
      Test.assert_eq ~expected:None (Natural.mul (power lx) (power (ly + 1))));
  it "should borrow across every byte and saturate at zero" (fun () ->
      (* natural.agda proves Base.order-agrees, sub-value, and sub-canonical:
         compare is the numeric order, and sub is exact subtraction
         saturated at zero, published canonically. *)
      let hex = Natural.of_digits ~radix:16 in
      let get = Option.get in
      for bytes = 1 to 40 do
        let power = get (hex ("1" ^ String.make (2 * bytes) '0')) in
        let ones = get (hex (String.make (2 * bytes) 'f')) in
        Test.assert_eq ~expected:ones (Natural.sub power (Natural.of_int 1));
        Test.assert_eq ~expected:(Natural.of_int 1) (Natural.sub power ones);
        Test.assert_eq ~expected:(Natural.of_int 0) (Natural.sub ones power);
        Test.assert_eq ~expected:(Natural.of_int 0) (Natural.sub power power);
        Test.require (Natural.compare ones power < 0) "compare disagrees";
        Test.require (Natural.compare power ones > 0) "compare disagrees";
        Test.require (Natural.compare power power = 0) "compare disagrees"
      done);
  it "should divide with a searched digit at every byte" (fun () ->
      (* natural.agda proves Base.div-loop-valid and div-mod-exact: every
         searched digit leaves a remainder below the divisor, so
         x = q * y + r with r < y; a zero divisor alone is refused. *)
      let hex = Natural.of_digits ~radix:16 in
      let get = Option.get in
      Test.assert_eq ~expected:None
        (Natural.div_mod (Natural.of_int 7) (Natural.of_int 0));
      for n = 1 to 12 do
        for m = 1 to n do
          let x = get (hex (String.make (2 * n) 'f' ^ "ed")) in
          List.iter
            (fun y ->
              let q, r = get (Natural.div_mod x y) in
              Test.require
                (Natural.compare r y < 0)
                "the remainder is not reduced";
              Test.assert_eq ~expected:(Some x)
                (Natural.add (get (Natural.mul q y)) r))
            [
              get (hex ("1" ^ String.make (2 * m) '0'));
              get (hex (String.make (2 * m) 'f'));
              get (hex ("8" ^ String.make ((2 * m) - 1) '1'));
            ]
        done
      done;
      let small = Natural.of_int 5 and large = Natural.of_int 9 in
      Test.assert_eq
        ~expected:(Some (Natural.of_int 0, small))
        (Natural.div_mod small large));
  it "should convert machine integers and words exactly at their limits"
    (fun () ->
      (* natural.agda proves Base.of-int-value, to-int-exact with the
         max_int lsr 8 guard, halves-round-trip, and halves-split: of_int and
         to_int are inverse up to max_int and to_int refuses everything
         above it; low_word reads back of_word and the low 64 bits. *)
      List.iter
        (fun n ->
          Test.assert_eq ~expected:(Some n) (Natural.to_int (Natural.of_int n)))
        [ 0; 1; 255; 256; (1 lsl 54) - 1; 1 lsl 54; max_int - 1; max_int ];
      let above =
        Option.get (Natural.add (Natural.of_int max_int) (Natural.of_int 1))
      in
      Test.assert_eq ~expected:None (Natural.to_int above);
      Test.assert_eq ~expected:None
        (Natural.to_int
           (Option.get (Natural.of_digits ~radix:16 "1ffffffffffffffff")));
      List.iter
        (fun (high, low) ->
          Test.assert_eq ~expected:(high, low)
            (Natural.low_word (Natural.of_word ~high ~low)))
        [
          (0, 0);
          (0, 0xffff_ffff);
          (0xffff_ffff, 0);
          (0xffff_ffff, 0xffff_ffff);
          (1, 2);
        ];
      (* Only the low 64 bits survive. *)
      Test.assert_eq ~expected:(0xdead_beef, 0x1234_5678)
        (Natural.low_word
           (Option.get (Natural.of_digits ~radix:16 "abcdef00deadbeef12345678"))));
  it "should read digits by the radix and underscore rules" (fun () ->
      (* natural.agda proves Numerals.loop-exact and the grammar lemmas:
         radixes outside 2 .. 16 are refused, digits at or above the radix
         are refused, a single underscore between digits is neutral, and the
         bound refuses exactly the values that do not fit. *)
      let read radix text = Natural.of_digits ~radix text in
      Test.assert_eq ~expected:None (read 1 "0");
      Test.assert_eq ~expected:None (read 17 "0");
      Test.assert_eq ~expected:None (read 2 "2");
      Test.assert_eq ~expected:None (read 10 "a");
      Test.assert_eq ~expected:(Some (Natural.of_int 255)) (read 16 "fF");
      Test.assert_eq ~expected:(Some (Natural.of_int 35)) (read 16 "2_3");
      Test.assert_eq ~expected:(read 10 "1234") (read 10 "1_2_3_4");
      Test.assert_eq ~expected:(read 2 "101") (read 2 "1_0_1");
      List.iter
        (fun text -> Test.assert_eq ~expected:None (read 10 text))
        [ ""; "_"; "_1"; "1_"; "1__2"; "1_\x00" ]);
  it "should print decimal digits without leading zeros at chunk borders"
    (fun () ->
      (* natural.agda proves ToString.to-string-value, to-string-canonical, and
         to-string-unique: the printed digits are the decimal value with no
         leading zero, padded to nine digits inside, and "0" for zero. *)
      List.iter
        (fun text ->
          Test.assert_eq ~expected:text
            (Natural.to_string (Option.get (Natural.of_digits ~radix:10 text))))
        [
          "0";
          "7";
          "999999999";
          "1000000000";
          "1000000001";
          "1000000000000000000";
          "1000000000000000005";
          "1000000005000000000";
          "123456789012345678901234567890";
        ];
      Test.assert_eq ~expected:"0" (Natural.to_string (Natural.of_int 0));
      let top =
        Option.get
          (Natural.of_digits ~radix:16
             (String.make (2 * Natural.max_bytes) 'f'))
      in
      let text = Natural.to_string top in
      Test.require (text.[0] <> '0') "a leading zero was printed";
      Test.assert_eq ~expected:(Some top) (Natural.of_digits ~radix:10 text));
  it "should refuse results past the bound" (fun () ->
      let top =
        Option.get
          (Natural.of_digits ~radix:16
             (String.make (2 * Natural.max_bytes) 'f'))
      in
      Test.assert_eq ~expected:None (Natural.add top (Natural.of_int 1));
      Test.assert_eq ~expected:None (Natural.mul top (Natural.of_int 2));
      Test.assert_eq ~expected:None
        (Natural.of_digits ~radix:16
           ("1" ^ String.make (2 * Natural.max_bytes) '0'));
      Test.assert_eq
        ~expected:(Some (Natural.of_int 1, Natural.of_int 0))
        (Natural.div_mod top top))
