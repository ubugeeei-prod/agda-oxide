let check compare =
  Test.describe "Runtime loops" @@ fun it ->
  it "should run no round, one round and several rounds" (fun () ->
      compare
        ~expected:[ "none"; "one"; "several" ]
        {|open import Agda.Builtin.String using (String; primShowNat; primStringFromList; primStringToList)

digits : List Nat → List String
digits [] = []
digits (n ∷ ns) = primShowNat n ∷ digits ns

none : String
none = primStringFromList (primStringToList "")

one : String
one = primStringFromList (primStringToList "a")

several : List String
several = digits (0 ∷ 9 ∷ 10 ∷ 9223372036854775808 ∷ 1000000000000000000000000000 ∷ [])
|})
