let check compare =
  Test.describe "Wasm primitives" @@ fun it ->
  it "should preserve the sign of zero across boxed float operations" (fun () ->
      compare ~expected:[ "signs" ]
        {|open import Agda.Builtin.Float using
  (Float; primFloatIsNegativeZero; primFloatMinus; primFloatNegate)

negative : Float → Bool
negative x = primFloatIsNegativeZero (primFloatNegate x)

signs : List Bool
signs = negative 0.0 ∷ negative (primFloatNegate 0.0) ∷
        negative (primFloatMinus 3.0 3.0) ∷ negative 1.0 ∷ []
|});
  it "should replace surrogate code points only after reducing modulo 1114112"
    (fun () ->
      compare ~expected:[ "boundary" ]
        {|open import Agda.Builtin.Char using (primNatToChar; primCharToNat)

code : Nat → Nat
code n = primCharToNat (primNatToChar (1114112 + n))

boundary : List Nat
boundary = code 55295 ∷ code 55296 ∷ code 57343 ∷ code 57344 ∷ []
|})
