{-# OPTIONS --safe --without-K #-}

module session_seals where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- What the kernel reads of a function, and what its seal keeps meanwhile.
record State (Tree : Set) : Set where
  constructor state
  field
    sealed : Bool
    tree : Maybe Tree
    withheld : Maybe Tree

open State using (tree)

module _ {Tree : Set} where

  withhold : State Tree → State Tree
  withhold s@(state true _ _) = s
  withhold (state false visible _) = state true nothing visible

  disclose : State Tree → State Tree
  disclose s@(state false _ _) = s
  disclose (state true _ hidden) = state false hidden nothing

  -- A visible definition has nothing to keep.
  visible : Maybe Tree → State Tree
  visible t = state false t nothing

  -- Changing scope and back gives the kernel the same definition.
  round-trip : ∀ t → disclose (withhold (visible t)) ≡ visible t
  round-trip t = refl

  -- Outside the scope no case tree can be read.
  hidden : ∀ t → tree (withhold (visible t)) ≡ nothing
  hidden t = refl

  -- Scopes that agree on a seal need not track whether it is applied.
  withhold-idempotent : ∀ s → withhold (withhold s) ≡ withhold s
  withhold-idempotent (state true _ _) = refl
  withhold-idempotent (state false _ _) = refl
