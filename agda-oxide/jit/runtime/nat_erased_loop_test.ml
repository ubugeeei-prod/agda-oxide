module Support = Nat_erased_support_test

let describe = Test.(describe)

let run () =
  describe "erased loop schedules" @@ fun it ->
  let agree, refused, main, exhausted =
    Support.(agree, refused, main, exhausted)
  in
  it "should run a self tail loop and spend the shared step budget" (fun () ->
      let body =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N._+_ acc 2) n\n"
        ^ main "N.suc (count 0 x)"
      in
      agree body [ 0; 3; 4096; 4097 ] [ Ok 1; Ok 7; Ok 8193; exhausted ]);
  it "should loop on the entry itself" (fun () ->
      agree "main : N.Nat → N.Nat\nmain N.zero = 5\nmain (N.suc n) = main n\n"
        [ 0; 9; 4096; 4097 ]
        [ Ok 5; Ok 5; Ok 5; exhausted ]);
  it "should resume after sequential loops and skip a loop in another arm"
    (fun () ->
      let body =
        "count : N.Nat → N.Nat → N.Nat\n\
         count acc N.zero = acc\n\
         count acc (N.suc n) = count (N.suc acc) n\n\
         main : N.Nat → N.Nat\n\
         main N.zero = 7\n\
         main (N.suc n) = N._+_ (count 0 n) (count 100 n)\n"
      in
      agree body [ 0; 1; 3 ] [ Ok 7; Ok 100; Ok 104 ];
      (* Only the selected arm's loop spends the budget. *)
      agree
        ("count : N.Nat → N.Nat → N.Nat\n\
          count acc N.zero = acc\n\
          count acc (N.suc n) = count (N.suc acc) n\n"
       ^ "pick : Bool → N.Nat → N.Nat\n\
          pick false n = count 0 n\n\
          pick true n = 1\n"
        ^ main "pick (N._<_ x 4000) x")
        [ 3; 4096; 4097 ]
        [ Ok 1; Ok 4096; exhausted ]);
  it "should carry records through loop state and return one" (fun () ->
      let body =
        "record Pair : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : N.Nat\n\
        \    snd : N.Nat\n\
         open Pair\n\
         fibs : Pair → N.Nat → Pair\n\
         fibs p N.zero = p\n\
         fibs (a , b) (N.suc n) = fibs (b , N._+_ a b) n\n"
        ^ main "N._+_ (fst (fibs (0 , 1) x)) (snd (fibs (0 , 1) 0))"
      in
      (* The last step also computes fib (n + 1), which overflows at 90. *)
      agree body [ 0; 1; 10; 89; 90 ]
        [ Ok 1; Ok 2; Ok 56; Ok 1779979416004714190; Error Scalar.out_of_range ]);
  it "should return the old fields together from a record fold" (fun () ->
      let body =
        {|record Pair : Set where
  constructor mk
  field left right : N.Nat

walk : N.Nat → Pair
walk N.zero = mk 0 1
walk (N.suc k) = mk (Pair.right (walk k)) (N.suc (Pair.left (walk k)))

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 4096 (Pair.left p)) (Pair.right p)
|}
        ^ main "encode (walk x)"
      in
      agree body
        [ 0; 1; 2; 4095; 4096; 4097; 0 ]
        [ Ok 1; Ok 4097; Ok 4098; Ok 8390656; Ok 8390657; exhausted; Ok 1 ]);
  it "should count all words in a record fold before reserving state" (fun () ->
      let program width =
        let words f = String.concat " " (List.init width f) in
        let field i = "w" ^ string_of_int i in
        let read i =
          "(N.suc (State." ^ field ((i + 1) mod width) ^ " (go k)))"
        in
        Printf.sprintf
          {|record State : Set where
  constructor mk
  field %s : N.Nat

go : N.Nat → State
go N.zero = mk %s
go (N.suc k) = mk %s
|}
          (words field) (words string_of_int) (words read)
        ^ main "State.w0 (go x)"
      in
      agree (program 8) [ 0; 1; 7; 8; 4096; 4097 ]
        [ Ok 0; Ok 2; Ok 14; Ok 8; Ok 4096; exhausted ];
      refused (program 9) "at most eight fold result words");
  it "should fold a primitive recursion with unchanged parameters" (fun () ->
      (* One seed, then one step per predecessor, reading the previous
         answer wherever the definition calls itself. *)
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 1\n\
         main (N.suc k) = N._*_ (N.suc k) (main k)\n"
        [ 0; 5; 20; 21 ]
        [ Ok 1; Ok 120; Ok 2432902008176640000; Error Scalar.out_of_range ];
      let pow =
        "pow : N.Nat → N.Nat → N.Nat\n\
         pow b N.zero = 1\n\
         pow b (N.suc k) = N._*_ b (pow b k)\n"
      in
      agree
        (pow ^ main "pow 3 x")
        [ 0; 4; 39; 40 ]
        [ Ok 1; Ok 81; Ok 4052555153018976267; Error Scalar.out_of_range ];
      (* A fold in an untaken arm spends no fuel, and a Boolean split in the
         step selects per iteration. *)
      agree
        (pow
       ^ "parity : Bool → N.Nat → N.Nat\n\
          parity b N.zero = 0\n\
          parity true (N.suc k) = N.suc (parity true k)\n\
          parity false (N.suc k) = N._*_ 2 (parity false k)\n\
          pick : Bool → N.Nat → N.Nat\n\
          pick true n = pow 2 n\n\
          pick false n = parity true n\n" ^ main "pick (N._<_ x 10) x")
        [ 3; 10; 4096; 4097 ]
        [ Ok 8; Ok 10; Ok 4096; exhausted ]);
  it "should fold a recursion whose parameters move by fixed strides" (fun () ->
      (* The loop recovers each parameter from the terminal value of an
         increase, or from the original value of a decrease, which
         saturates at zero. *)
      let series =
        "series : N.Nat → N.Nat → N.Nat → N.Nat\n\
         series a d N.zero = a\n\
         series a d (N.suc k) = N._+_ a (series (N._+_ a d) d k)\n\
         down : N.Nat → N.Nat → N.Nat\n\
         down a N.zero = a\n\
         down a (N.suc k) = N._+_ a (down (N._-_ a 3) k)\n"
      in
      agree
        (series ^ main "series 2 x x")
        [ 0; 1; 3; 4096; 4097 ]
        [ Ok 2; Ok 5; Ok 26; Ok 34368135170; exhausted ];
      agree
        (series ^ main "down 10 x")
        [ 0; 2; 5; 100 ]
        [ Ok 10; Ok 21; Ok 22; Ok 22 ];
      (* The terminal sum is checked before the seed. *)
      agree
        (series ^ main "series 4611686018427387900 2 x")
        [ 1; 2 ]
        [ Error Scalar.out_of_range; Error Scalar.out_of_range ]);
  it "should fold a recursion with seeds for zero and one" (fun () ->
      (* Reading both answers carries both. Reading only the older one
         steps by two from the seed the parity selects. Reading only the
         recent one starts from the seed for one. *)
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc N.zero) = 1\n\
         main (N.suc (N.suc n)) = N._+_ (main (N.suc n)) (main n)\n"
        [ 0; 1; 10; 90; 91 ]
        [ Ok 0; Ok 1; Ok 55; Ok 2880067194370816120; Error Scalar.out_of_range ];
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = 0\n\
         main (N.suc N.zero) = 7\n\
         main (N.suc (N.suc n)) = N.suc (main n)\n"
        [ 0; 1; 8; 9; 8193; 8194 ]
        [ Ok 0; Ok 7; Ok 4; Ok 11; Ok 4103; exhausted ];
      agree
        "main : N.Nat → N.Nat\n\
         main N.zero = N.suc 4611686018427387903\n\
         main (N.suc N.zero) = 3\n\
         main (N.suc (N.suc n)) = N.suc (main (N.suc n))\n"
        [ 0; 1; 5; 4097; 4098 ]
        [ Error Scalar.out_of_range; Ok 3; Ok 7; Ok 4099; exhausted ])
