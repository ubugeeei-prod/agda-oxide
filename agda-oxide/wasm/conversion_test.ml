let check compare =
  Test.describe "Natural conversion" @@ fun it ->
  it "should pad internal decimal groups with zeroes" (fun () ->
      compare ~expected:[ "decimal" ]
        {|open import Agda.Builtin.String using (String; primShowNat)

decimal : String
decimal = primShowNat 1000000000000000000000000007
|})
