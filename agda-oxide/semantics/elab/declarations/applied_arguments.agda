{-# OPTIONS --safe --without-K #-}

module applied_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Only complete readings retaining the synthetic module head count.
-- Once two such readings exist the argument list is ambiguous.
module Readings (Arguments : Set) where
  data Candidate : Set where
    discarded : Candidate
    kept : Arguments → Candidate

  data Result : Set where
    missing ambiguous : Result
    unique : Arguments → Result

  scan : Result → List Candidate → Result
  scan ambiguous _ = ambiguous
  scan missing [] = missing
  scan (unique xs) [] = unique xs
  scan missing (discarded ∷ rest) = scan missing rest
  scan (unique xs) (discarded ∷ rest) = scan (unique xs) rest
  scan missing (kept xs ∷ rest) = scan (unique xs) rest
  scan (unique _) (kept _ ∷ rest) = ambiguous

  discard-neutral : ∀ choice rest →
    scan choice (discarded ∷ rest) ≡ scan choice rest
  discard-neutral missing rest = refl
  discard-neutral (unique _) rest = refl
  discard-neutral ambiguous rest = refl

  second-is-ambiguous : ∀ xs ys rest →
    scan missing (kept xs ∷ kept ys ∷ rest) ≡ ambiguous
  second-is-ambiguous xs ys rest = refl
