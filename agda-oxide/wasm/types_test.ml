let check compare =
  Test.describe "Wasm types" @@ fun it ->
  it "should keep naturals, words and floats of the same bits apart" (fun () ->
      compare
        ~expected:[ "natural"; "word"; "float" ]
        {|open import Agda.Builtin.Word using (Word64; primWord64FromNat)
open import Agda.Builtin.Float using (Float; primNatToFloat)

natural : Nat
natural = 4607182418800017408

word : Word64
word = primWord64FromNat natural

float : Float
float = primNatToFloat 1
|})
