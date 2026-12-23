let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should track mutual calls under universe-polymorphic projections"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Ex {a b : Level} {A : Set a} (F : A → Set b) : Set (a ⊔ b) where
  pack : (x : A) → F x → Ex F
first : ∀ {a b} {A : Set a} {F : A → Set b} → Ex F → A
first (pack x p) = x
second : ∀ {a b} {A : Set a} {F : A → Set b} → (p : Ex F) → F (first p)
second (pack x p) = p
Goal : Set
Goal = Ex (λ x → Ex (λ y → x ≡ suc y))
theorem : Nat → Goal
theorem n = pack (suc n) (pack n refl)
mutual
  f : Nat → Nat
  f zero = zero
  f (suc n) = first (second (theorem (g n)))
  g : Nat → Nat
  g n = first (second (theorem (f (%s))))
|}
          argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "termination checking failed for f");
  it "should retain indirect recursion under a checked dependent projection"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Ex {A : Set} (F : A → Set) : Set where
  pack : (x : A) → F x → Ex F
first : ∀ {A : Set} {F : A → Set} → Ex F → A
first (pack x p) = x
second : ∀ {A : Set} {F : A → Set} → (p : Ex F) → F (first p)
second (pack x p) = p
Goal : Set
Goal = Ex (λ x → Ex (λ y → x ≡ suc y))
theorem : Nat → Goal
theorem n = pack (suc n) (pack n refl)
mutual
  f : Nat → Nat
  f zero = zero
  f (suc n) = first (second (theorem (g n)))
  g : Nat → Nat
  g n = first (second (theorem (f (%s))))
|}
          argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "suc n") "termination checking failed for f")
