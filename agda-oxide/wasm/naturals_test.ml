let check compare =
  Test.describe "Natural representations" @@ fun it ->
  it "should return to the smaller representation after subtraction" (fun () ->
      compare ~expected:[ "edges" ]
        {|edges : List Nat
edges = (9223372036854775808 - 1) ∷ (1073741822 - 1) ∷ (1073741822 - 1073741823) ∷ []
|})
