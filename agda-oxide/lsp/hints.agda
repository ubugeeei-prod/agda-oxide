{-# OPTIONS --safe --without-K #-}

module hints where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of a declaration's code lens: open goals are named before
-- errors, because the published diagnostics report every goal as an
-- error, and a declaration without either checks. interaction_test.ml
-- checks the native lenses; this model does not prove them.

data Status : Set where
  goals : Nat → Status
  fails : Status
  checks : Status

status : (holes errors : Nat) → Status
status (suc h) errors = goals (suc h)
status zero (suc e) = fails
status zero zero = checks

-- A goal's own error never hides the goal.
goal-first : ∀ h e → status (suc h) e ≡ goals (suc h)
goal-first h e = refl

-- Only a declaration without goals and errors checks.
clean : status zero zero ≡ checks
clean = refl
