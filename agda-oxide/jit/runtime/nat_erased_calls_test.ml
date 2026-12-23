module Support = Nat_erased_support_test

let run () =
  Test.describe "recursive calls of erased code" @@ fun it ->
  let agree, refused, main = Support.(agree, refused, main) in
  it "should find the call behind a binding and under operands" (fun () ->
      agree
        ({|scan : N.Nat → N.Nat → N.Nat
scan a N.zero = a
scan a (N.suc n) = N._+_ (N._*_ 2 (scan (N._+_ a 1) n)) 1
|}
       ^ main "scan 3 x")
        [ 0; 1; 2 ] [ Ok 3; Ok 9; Ok 23 ]);
  it "should accept a step that splits only on Booleans" (fun () ->
      let choose =
        {|choose : Bool → N.Nat → N.Nat
choose b N.zero = 1
choose true (N.suc n) = N._+_ (choose true n) 2
choose false (N.suc n) = N.suc (choose false n)
|}
      in
      agree
        (choose ^ main "choose (N._<_ 2 x) x")
        [ 0; 2; 5 ] [ Ok 1; Ok 3; Ok 11 ]);
  it "should refuse a tail call beside another recursive call" (fun () ->
      refused
        ({|mixed : N.Nat → N.Nat → N.Nat
mixed a N.zero = a
mixed a (N.suc n) = mixed (mixed a n) n
|}
       ^ main "mixed 0 x")
        "mixes a tail call with another recursive call")
