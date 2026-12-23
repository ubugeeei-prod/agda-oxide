{-# OPTIONS --safe --without-K #-}

module hidden_relations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)

-- A polymorphic proof takes a level and a carrier before the indices of its
-- relation. The expected type mentions the indices alone.
Symmetric : {ℓ : Level} {A : Set ℓ} → (A → A → Set ℓ) → Set ℓ
Symmetric R = ∀ {x y} → R x y → R y x

sym : {ℓ : Level} {A : Set ℓ} → Symmetric (_≡_ {A = A})
sym refl = refl

-- Fixing the surplus parameters gives the proof at the expected type, with
-- the indices still bound.
specialized : {ℓ : Level} (A : Set ℓ) → Symmetric (_≡_ {A = A})
specialized {ℓ} A = sym {ℓ} {A}

-- The specialized proof is the original one at each pair of indices.
same-proof : {ℓ : Level} (A : Set ℓ) {x y : A} (p : x ≡ y) →
  specialized A p ≡ sym p
same-proof A p = refl
