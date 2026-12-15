let check compare =
  Test.describe "Natural limb arithmetic" @@ fun it ->
  it "should carry and borrow through three full limbs" (fun () ->
      compare ~expected:[ "wide" ]
        {|wide : List Nat
wide = (79228162514264337593543950335 + 1)
     ∷ (79228162514264337593543950336 - 1)
     ∷ []
|})
