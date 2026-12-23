{-# OPTIONS --safe --without-K #-}

module index_partial_eta where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

open Σ using (fst; snd)

-- A pair that contains one of its own projections. The equation says only
-- how the other field changes, so it is no cycle.
module _ {A B : Set} where
  Pair : Set
  Pair = Σ A (λ _ → B)

  second : (p : Pair) (y : B) → p ≡ (fst p , y) → snd p ≡ y
  second p y e = ap e
    where
    ap : ∀ {q} → p ≡ q → snd p ≡ snd q
    ap refl = refl

  rebuild : (p : Pair) (y : B) → snd p ≡ y → p ≡ (fst p , y)
  rebuild p y refl = refl

  -- Solving the field equation and expanding again gives the first equation.
  round-trip : (p : Pair) (y : B) (e : snd p ≡ y) →
               second p y (rebuild p y e) ≡ e
  round-trip p y refl = refl
