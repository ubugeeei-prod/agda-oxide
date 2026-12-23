{-# OPTIONS --safe --without-K #-}

module path_applications where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A reversal for some relation. Two instances exist, so only the expected
-- result says which relation is meant.
record Reversal (R : Bool → Bool → Set) : Set where
  field reverse : ∀ {x y} → R x y → R y x
open Reversal ⦃ ... ⦄ using (reverse)

sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
sym refl = refl

instance
  equality : Reversal _≡_
  equality = record { reverse = sym }

  anything : Reversal (λ _ _ → Bool)
  anything = record { reverse = λ b → b }

-- The endpoints of the argument follow from those of the result.
reversed : ∀ {x y : Bool} → x ≡ y → y ≡ x
reversed p = reverse {_≡_} p

_ : reversed {true} refl ≡ refl
_ = refl
