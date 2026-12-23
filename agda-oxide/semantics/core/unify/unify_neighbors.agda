{-# OPTIONS --safe --without-K #-}

module unify_neighbors where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A comparison either fails or leaves a store of solutions and equations.
-- [settled] says that comparing a pair again right after a success changes
-- nothing: its solutions hold, and what it postponed is already postponed.
module Repeat (Store Value : Set)
  (compare : Value → Value → Store → Maybe Store)
  (settled : ∀ l r s {t} → compare l r s ≡ just t → compare l r t ≡ just t)
  where

  _then_ : Maybe Store → (Store → Maybe Store) → Maybe Store
  nothing then _ = nothing
  just s then f = f s

  -- Skipping the second of two equal neighbors gives the same result.
  skip : ∀ l r s →
    (compare l r s then compare l r) ≡ compare l r s
  skip l r s with compare l r s in eq
  ... | nothing = refl
  ... | just t = settled l r s eq
