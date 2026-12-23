{-# OPTIONS --safe --without-K #-}

module metas_level_trials where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

-- A trial runs its steps in order and keeps the new store only if all fit.
data Outcome (Store : Set) : Set where
  fits : Store → Outcome Store
  mismatch : Outcome Store

module _ {Store : Set} where

  run : List (Store → Outcome Store) → Store → Outcome Store
  run [] s = fits s
  run (step ∷ steps) s with step s
  ... | fits next = run steps next
  ... | mismatch = mismatch

  keep : Store → Outcome Store → Store
  keep old (fits new) = new
  keep old mismatch = old

  check : (Store → Bool) → Store → Outcome Store
  check test s with test s
  ... | true = fits s
  ... | false = mismatch

  -- A step that only verifies cannot change what is committed.
  verified : ∀ test s {new} → check test s ≡ fits new → new ≡ s
  verified test s eq with test s
  verified test s refl | true = refl

  -- A failing first step restores the store it started from.
  rejected : ∀ test steps s → test s ≡ false →
             keep s (run (check test ∷ steps) s) ≡ s
  rejected test steps s eq rewrite eq = refl
