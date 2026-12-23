{-# OPTIONS --safe --without-K #-}

module declaration_modules where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An opened module application exposes two views of the same application.
-- The opening may rename a member or leave it out, while qualified paths
-- still refer to the applied module's original members.
module Input (n : ℕ) where
  value : ℕ
  value = n

  next : ℕ
  next = suc n

module Opening where
  open module Applied = Input 2 public using () renaming (value to selected)

qualified-next : Opening.Applied.next ≡ 3
qualified-next = refl

selected-value : Opening.selected ≡ Opening.Applied.value
selected-value = refl
