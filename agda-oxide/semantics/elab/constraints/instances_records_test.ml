let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should recover an eta record from both projected fields of an instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source family =
        {|open import Agda.Primitive using (Level; lsuc; _⊔_; Setω)
open import Agda.Builtin.Sigma using (Σ)
record Container (s p : Level) : Set (lsuc (s ⊔ p)) where
  field
    Shape : Set s
    Position : Shape → Set p
open Container
record Action (u : Level → Level) (F : {a : Level} → Set a → Set (u a)) : Setω where
  field act : {a : Level} {A : Set a} → F A → F A
open Action ⦃ ... ⦄
record Law (u : Level → Level) (F : {a : Level} → Set a → Set (u a)) ⦃ _ : Action u F ⦄ : Setω where
private variable
  s p : Level
  C : Container s p
interpret : Container s p → {a : Level} → Set a → Set (s ⊔ p ⊔ a)
interpret D X = Σ (Shape D) (λ s → Position D s → X)
levels : Container s p → Level → Level
levels {s} {p} D a = a ⊔ s ⊔ p
instance
  action : Action (levels C) (λ {a} → interpret C {a})
  action .act x = x
different : Container s p → {a : Level} → Set a → Set (s ⊔ p ⊔ a)
different D X = Σ (Shape D) (λ s → Position D s → Position D s → X)
law : Law (levels C) (λ {a} → |}
        ^ family ^ {| C {a})
law = record {}
|}
      in
      accepts ~bare:true ~options (source "interpret");
      rejects ~bare:true ~options (source "different")
        "No instance of type Action")
