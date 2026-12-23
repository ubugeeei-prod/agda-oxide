let register it =
  it "should subtract the second operand from the first and require both"
    (fun () ->
      Source_cases.accepts ~bare:true
        {|module Demo where
open import Agda.Builtin.Float using (Float; primFloatMinus)
open import Agda.Builtin.Equality using (_≡_; refl)
difference : primFloatMinus 8.0 3.0 ≡ 5.0
difference = refl
|};
      Source_cases.rejects ~bare:true
        {|module Demo where
open import Agda.Builtin.Float using (Float)
open import Agda.Builtin.Equality using (_≡_; refl)
primitive primFloatMinus : Float → Float
|}
        "primFloatMinus does not have the type of the primitive")
