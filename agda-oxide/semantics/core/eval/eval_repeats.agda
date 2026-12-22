{-# OPTIONS --safe --without-K #-}

module eval_repeats where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Comparison of a repeated pattern variable with its first binding. The
-- operands of one head decide a match together. A mismatch counts only if
-- the head cannot compute.
data Outcome : Set where
  matched unmatched undecided : Outcome

operand : Bool → Outcome → Outcome
operand false unmatched = undecided
operand certain outcome = outcome

spine : Bool → List Outcome → Outcome
spine certain [] = matched
spine certain (matched ∷ rest) = spine certain rest
spine certain (unmatched ∷ rest) = operand certain unmatched
spine certain (undecided ∷ rest) = undecided

data All : List Outcome → Set where
  [] : All []
  _∷_ : ∀ {o os} → o ≡ matched → All os → All (o ∷ os)

-- A match needs every operand to match.
complete : ∀ certain os → spine certain os ≡ matched → All os
complete certain [] refl = []
complete certain (matched ∷ os) p = refl ∷ complete certain os p
complete false (unmatched ∷ os) ()
complete true (unmatched ∷ os) ()

-- A head that can compute never refutes a match.
data Refuted : Outcome → Set where
  refuted : Refuted unmatched

data ⊥ : Set where

cautious : ∀ os → Refuted (spine false os) → ⊥
cautious (matched ∷ os) p = cautious os p
