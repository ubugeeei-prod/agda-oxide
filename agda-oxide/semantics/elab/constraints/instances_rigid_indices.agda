{-# OPTIONS --safe --without-K #-}

module instances_rigid_indices where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- A constant family has the same type at every argument. An index that
-- is the argument itself tells two arguments apart, so no solution for the
-- family's result can be constant.
data At : Bool → Bool → Set where
  at : ∀ {b} → At b b

Constant : (Bool → Set) → Set
Constant F = ∀ a b → F a → F b

rigid : Constant (At true) → ⊥
rigid constant with constant true false at
... | ()

-- An index that does not mention the argument rules nothing out.
fixed : Constant (λ _ → At true true)
fixed _ _ x = x
