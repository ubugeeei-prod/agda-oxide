let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should delay a carrier's implicit level through instance projection"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical --erasure --postfix-projections #-}\n"
      in
      let source domain level =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; Setω; lsuc)
open import Agda.Builtin.Sigma using (Σ; fst)
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    carrier : T → Set level
open Underlying ⦃ ... ⦄ using (level; carrier)

private variable
  a b : Level
  A : Set a
  B : %s → Set b

instance
  atType : Underlying (Set a)
  atType {a} .level = a
  atType .carrier x = x
  underlying : ⦃ ua : Underlying A ⦄ → Underlying (Σ (carrier A) B)
  underlying ⦃ ua ⦄ .level = %s
  underlying .carrier x = carrier (x .fst)
|}
          domain level
      in
      accepts ~options ~bare:true (source "A" "ua .level");
      rejects ~options ~bare:true
        (source "Set b" "ua .level")
        "unsolved constraint";
      rejects ~options ~bare:true (source "A" "lsuc (ua .level)") "!=< lsuc")
