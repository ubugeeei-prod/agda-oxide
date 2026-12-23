{-# OPTIONS --safe --without-K #-}

module expression_equivalences where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; lsuc; _⊔_)

record _≃_ {ℓ ℓ′ : Level} (A : Set ℓ) (B : Set ℓ′) : Set (ℓ ⊔ ℓ′) where
  constructor equivalence
  field
    to : A → B
    from : B → A
    from-to : ∀ x → from (to x) ≡ x

-- The forward map abstracts both levels before both carriers.
forward : (ℓ ℓ′ : Level) (A : Set ℓ) (B : Set ℓ′) → A ≃ B → A → B
forward ℓ ℓ′ A B = _≃_.to

-- An inverse section can abstract each carrier after its own level.
backward : (ℓ : Level) (A : Set ℓ) (ℓ′ : Level) (B : Set ℓ′) → A ≃ B → B → A
backward ℓ A ℓ′ B = _≃_.from

-- A checked operand determines its two levels and carriers, so both heads
-- take them from it, each in its own order, and no type is left to infer.
module Supplied {ℓ ℓ′ : Level} {A : Set ℓ} {B : Set ℓ′} (e : A ≃ B) where

  round-trip : ∀ x → backward ℓ A ℓ′ B e (forward ℓ ℓ′ A B e x) ≡ x
  round-trip = _≃_.from-to e

-- An operand [f x] whose result is an equivalence supplies the carriers at
-- [x], also when they depend on it.
module Dependent {ℓ ℓ′ : Level} {I : Set ℓ} (A B : I → Set ℓ′)
  (f : ∀ i → A i ≃ B i) where

  at : ∀ i → A i → B i
  at i = forward ℓ′ ℓ′ (A i) (B i) (f i)

  at-operand : ∀ i x → at i x ≡ _≃_.to (f i) x
  at-operand i x = refl
