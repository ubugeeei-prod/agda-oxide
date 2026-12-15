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

-- The helper uses the clause's argument in the body. From outside the
-- clause the same argument becomes a parameter of the named module.
increment : ℕ → ℕ
increment n = next
  module Capture where
    next : ℕ
    next = suc n

captured-next : ∀ n → Capture.next n ≡ increment n
captured-next n = refl

zero-branch : ℕ → ℕ
zero-branch zero = helper
  module ZeroBranch where
  helper : ℕ
  helper = 7
zero-branch (suc n) = ZeroBranch.helper

successor-branch : ℕ → ℕ
successor-branch zero = 0
successor-branch (suc n) = helper
  module SuccessorBranch where
  helper : ℕ
  helper = n

fixed-argument-omitted : ZeroBranch.helper ≡ 7
fixed-argument-omitted = refl

earlier-module-in-scope : zero-branch 3 ≡ 7
earlier-module-in-scope = refl

remaining-argument-exposed : SuccessorBranch.helper 5 ≡ 5
remaining-argument-exposed = refl
