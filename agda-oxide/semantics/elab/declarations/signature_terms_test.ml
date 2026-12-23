let register it =
  it "should check the dependent pair signature at independent levels"
    (fun () ->
      let source extra =
        {|module Demo where
open import Agda.Primitive using (_⊔_)
record Pair {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor pair
  field
    first : A
    second : B first
|}
        ^ extra ^ "{-# BUILTIN SIGMA Pair #-}\n"
      in
      Source_cases.accepts ~bare:true (source "");
      Source_cases.rejects ~bare:true (source "    extra : A\n")
        "SIGMA needs a record type with two fields")
