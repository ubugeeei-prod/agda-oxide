let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should leave a path carrier open until its endpoint type computes"
    (fun () ->
      let source carrier point =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
data S¹ : Set where
  base : S¹
  loop : base ≡ base
data Hub (A : Set) (n : Nat) : Set where
  ∣_∣ : A → Hub A n
Trunc : Set → Nat → Set
Trunc A zero = ⊤
Trunc A (suc n) = Hub A n
∣_∣ₕ : {A : Set} {n : Nat} → A → Trunc A n
∣_∣ₕ {n = zero} a = tt
∣_∣ₕ {n = suc n} a = ∣ a ∣
postulate
  post : (p : _≡_ {A = %s} %s %s) → p ≡ (λ _ → %s)
help : (λ i → ∣ loop i ∣ₕ) ≡ (λ _ → ∣ base ∣ₕ)
help = post _
|}
          carrier point point point
      in
      let options = "{-# OPTIONS --cubical #-}\n" in
      let accepts = accepts ~bare:true ~options in
      let rejects = rejects ~bare:true ~options in
      accepts (source "Hub S¹ 1" "∣ base ∣");
      accepts (source "Trunc S¹ 2" "∣ base ∣ₕ");
      rejects (source "Hub Nat 1" "∣ zero ∣") "S¹ !=< Nat";
      rejects (source "Nat" "zero") "!=< Nat")
