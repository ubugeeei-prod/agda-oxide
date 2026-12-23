{-# OPTIONS --safe --without-K #-}

module head_macros where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

module _ {Goal Result : Set} where
  -- A check reads the goal of the operand that it is in. It can change the
  -- goal for its own operands.
  Check : Set
  Check = Maybe Goal → Σ Result (λ _ → Maybe Goal)

  -- The check of an operand runs under its goal, and then the goal of the
  -- enclosing operand is current again.
  within : Goal → Check → Check
  within goal check previous = fst (check (just goal)) , previous

  restores-goal : ∀ goal check previous →
    snd (within goal check previous) ≡ previous
  restores-goal goal check previous = refl

  -- The enclosing goal does not reach the operand.
  ignores-enclosing : ∀ goal check previous other →
    fst (within goal check previous) ≡ fst (within goal check other)
  ignores-enclosing goal check previous other = refl
