{-# OPTIONS --safe --without-K #-}

module expression_codomain where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Ex {X : Set} (F : X → Set) : Set where
  pack : (x : X) → F x → Ex F

first : ∀ {X : Set} {F : X → Set} → Ex F → X
first (pack x _) = x

second : ∀ {X : Set} {F : X → Set} → (p : Ex F) → F (first p)
second (pack _ proof) = proof

-- Reconstructing the proof application and its index preserves the
-- dependent type. Forcing the index still projects the witness.
apply : {A X : Set} {F : X → Set} (proof : A → Ex F)
      → (a : A) → F (first (proof a))
apply proof a = second (proof a)

example : Nat → Ex (λ x → x ≡ zero)
example zero    = pack zero refl
example (suc n) = example n

forced : first (example 3) ≡ zero
forced = apply example 3
