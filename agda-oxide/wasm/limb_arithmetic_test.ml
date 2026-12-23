let check compare =
  Test.describe "Limb arithmetic" @@ fun it ->
  it "should multiply limbs whose partial products all carry" (fun () ->
      compare
        ~expected:[ "full"; "square"; "mixed" ]
        {|full : Nat
full = 79228162514264337593543950335

square : Nat
square = full * full

mixed : List Nat
mixed = (full * 4294967295) ∷ (4294967296 * 18446744073709551616) ∷ []
|});
  it "should divide by one limb, by several and by a larger divisor" (fun () ->
      compare
        ~expected:[ "quotients"; "remainders" ]
        {|quotient remainder : Nat → Nat → Nat
quotient n divisor-1 = div-helper 0 divisor-1 n divisor-1
remainder n divisor-1 = mod-helper 0 divisor-1 n divisor-1

quotients : List Nat
quotients = quotient 340282366920938463463374607431768211455 2
          ∷ quotient 340282366920938463463374607431768211455 18446744073709551615
          ∷ quotient 79228162514264337593543950336 79228162514264337593543950336
          ∷ []

remainders : List Nat
remainders = remainder 340282366920938463463374607431768211455 2
           ∷ remainder 340282366920938463463374607431768211454 18446744073709551615
           ∷ remainder 79228162514264337593543950336 79228162514264337593543950336
           ∷ []
|})
