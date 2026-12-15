let check compare =
  Test.describe "Lowered statements" @@ fun it ->
  it "should evaluate all tail-call arguments before replacing their locals"
    (fun () ->
      compare ~expected:[ "swapped" ]
        {|swap : Nat → Nat → Nat → Nat
swap zero x y = x
swap (suc n) x y = swap n y x

swapped : Nat
swapped = swap 7 10 20
|})
