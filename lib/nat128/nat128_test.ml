let parse s = Option.get (Nat128.of_digits ~radix:10 s)
let decimal x = Nat128.to_string (Option.get x)

let () =
  Test.describe "bounded unsigned arithmetic" @@ fun it ->
  it "should distinguish overflow from malformed or separated digits" (fun () ->
      List.iter
        (fun s -> Test.assert_eq ~expected:None (Nat128.of_digits ~radix:10 s))
        [
          "";
          "_";
          "1_";
          "_1";
          "1__2";
          "a";
          "!";
          "340282366920938463463374607431768211456";
        ];
      List.iter
        (fun radix ->
          Test.assert_eq ~expected:None (Nat128.of_digits ~radix "2"))
        [ 1; 2; 17 ];
      Test.assert_eq
        ~expected:(Some (Nat128.of_int 255))
        (Nat128.of_digits ~radix:16 "f_F");
      Test.assert_eq
        ~expected:(Some (Nat128.of_int 10))
        (Nat128.of_digits ~radix:2 "10_10");
      Test.assert_eq
        ~expected:(Some (Nat128.of_int 0))
        (Nat128.of_digits ~radix:10 (String.make 10000 '0'));
      (* ByteScaling.word in nat128.agda: a carry out of the top byte in
         any prefix means the numeral is at least 2^128. *)
      let hex zeros =
        Nat128.of_digits ~radix:16 ("1" ^ String.make zeros '0')
      in
      Test.assert_eq ~expected:None (hex 32);
      Test.assert_eq ~expected:None (hex 33);
      Test.assert_eq ~expected:(Some (Nat128.of_int (1 lsl 60))) (hex 15);
      Test.assert_eq ~expected:"21267647932558653966460912964485513216"
        (decimal (hex 31)));
  it "should preserve the int boundary and both unsigned word halves" (fun () ->
      Test.assert_eq ~expected:(Some max_int)
        (Nat128.to_int (Nat128.of_int max_int));
      Test.assert_eq ~expected:None
        (Nat128.to_int
           (Option.get (Nat128.add (Nat128.of_int max_int) (Nat128.of_int 1))));
      List.iter
        (fun (high, low) ->
          Test.assert_eq ~expected:(high, low)
            (Nat128.low_word (Nat128.of_word ~high ~low)))
        [ (0, 0); (0xffff_ffff, 0x8000_0000); (0x8000_0000, 0xffff_ffff) ];
      Test.assert_eq ~expected:(0, 3)
        (Nat128.low_word (parse "18446744073709551619"));
      List.iter
        (fun f ->
          Test.raises ~expected:"invalid argument"
            ~matches:(function Invalid_argument _ -> true | _ -> false)
            f)
        [
          (fun () -> ignore (Nat128.of_int (-1)));
          (fun () -> ignore (Nat128.of_word ~high:(-1) ~low:0));
          (fun () -> ignore (Nat128.of_word ~high:0 ~low:(-1)));
          (fun () -> ignore (Nat128.of_word ~high:0x1_0000_0000 ~low:0));
          (fun () -> ignore (Nat128.of_word ~high:0 ~low:0x1_0000_0000));
        ]);
  it "should retain the leading one at decimal powers of ten" (fun () ->
      for exponent = 0 to 38 do
        let digits = "1" ^ String.make exponent '0' in
        Test.assert_eq ~expected:digits (Nat128.to_string (parse digits))
      done);
  it "should propagate carries and borrows across all sixteen bytes" (fun () ->
      let largest = "340282366920938463463374607431768211455" in
      let top = parse largest and one = Nat128.of_int 1 in
      let base = parse "18446744073709551616" in
      Test.assert_eq ~expected:largest
        (decimal (Nat128.add (Nat128.sub top one) one));
      Test.assert_eq ~expected:None (Nat128.add top one);
      (* ByteAddition.across in nat128.agda: the low byte carries one. *)
      Test.assert_eq
        ~expected:(Some (Nat128.of_int 256))
        (Nat128.add (Nat128.of_int 255) one);
      Test.assert_eq ~expected:None (Nat128.mul top (Nat128.of_int 2));
      Test.assert_eq ~expected:None (Nat128.mul base base);
      let top_byte = parse "1329227995784915872903807060280344576" in
      Test.assert_eq ~expected:None (Nat128.mul (Nat128.of_int 256) top_byte);
      Test.assert_eq ~expected:None (Nat128.mul top_byte (Nat128.of_int 256));
      Test.assert_eq ~expected:largest
        (decimal
           (Nat128.mul (Nat128.sub base one) (Option.get (Nat128.add base one))));
      Test.assert_eq ~expected:"0" (Nat128.to_string (Nat128.sub one base));
      Test.assert_eq ~expected:None (Nat128.div_mod top (Nat128.of_int 0));
      Test.assert_eq
        ~expected:(Some (Nat128.sub base one, Nat128.sub base one))
        (Nat128.div_mod top base);
      Test.assert_eq
        ~expected:(Some (one, Nat128.of_int 0))
        (Nat128.div_mod top top));
  it "should agree with machine arithmetic over small inputs" (fun () ->
      for i = 0 to 128 do
        let a = i * 1234567 and b = (i * 13) + 1 in
        let x = Nat128.of_int a and y = Nat128.of_int b in
        Test.assert_eq ~expected:(Some (Nat128.of_int (a + b))) (Nat128.add x y);
        Test.assert_eq ~expected:(Some (Nat128.of_int (a * b))) (Nat128.mul x y);
        Test.assert_eq
          ~expected:(Nat128.of_int (max 0 (a - b)))
          (Nat128.sub x y);
        Test.assert_eq
          ~expected:(Some (Nat128.of_int (a / b), Nat128.of_int (a mod b)))
          (Nat128.div_mod x y)
      done)
