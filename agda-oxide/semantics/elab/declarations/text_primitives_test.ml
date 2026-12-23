let register it =
  it "should apply string append in order and require both inputs" (fun () ->
      Source_cases.accepts ~bare:true
        {|module Demo where
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Equality using (_≡_; refl)
joined : primStringAppend "α" "β" ≡ "αβ"
joined = refl
|};
      Source_cases.rejects ~bare:true
        {|module Demo where
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Equality using (_≡_; refl)
primitive primStringAppend : String → String
|}
        "primStringAppend does not have the type of the primitive")
