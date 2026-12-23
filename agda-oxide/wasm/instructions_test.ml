let check compare =
  Test.describe "Wasm instructions" @@ fun it ->
  it "should read constants back across every length of an immediate" (fun () ->
      compare ~expected:[ "small"; "words" ]
        {|open import Agda.Builtin.Word using (Word64; primWord64FromNat)

small : List Nat
small = 61 ∷ 62 ∷ 8189 ∷ 8190 ∷ 1048573 ∷ 1048574 ∷ 134217725 ∷ 134217726 ∷ []

words : List Word64
words = primWord64FromNat 9223372036854775807
      ∷ primWord64FromNat 9223372036854775808
      ∷ primWord64FromNat 18446744073709551615
      ∷ []
|})
