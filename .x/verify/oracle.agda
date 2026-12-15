{-# OPTIONS --safe --without-K #-}

module oracle where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The feature oracle judges a rejection by both the exit status and
-- the presence of the case's expected diagnostic in the captured log.
data Expectation : Set where
  accept reject : Expectation

data Observation : Set where
  exit-zero infrastructure-failure : Observation
  exit-42 : Bool → Observation

matches : Expectation → Observation → Bool
matches accept exit-zero = true
matches reject exit-zero = false
matches accept (exit-42 found) = false
matches reject (exit-42 found) = found
matches expectation infrastructure-failure = false

rejection-needs-diagnostic : ∀ observed → matches reject observed ≡ true →
  observed ≡ exit-42 true
rejection-needs-diagnostic (exit-42 true) proof = refl

infrastructure-never-passes : ∀ expected →
  matches expected infrastructure-failure ≡ false
infrastructure-never-passes accept = refl
infrastructure-never-passes reject = refl
