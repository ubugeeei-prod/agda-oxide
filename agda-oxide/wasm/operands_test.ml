let check compare =
  Test.describe "Inline numeric operands" @@ fun it ->
  it "should promote the sum at the first non-small payload" (fun () ->
      compare ~expected:[ "boundary" ]
        {|add : Nat → Nat → Nat
add x y = x + y

boundary : Nat
boundary = add 536870911 536870911
|})
