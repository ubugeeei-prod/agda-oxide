{-# OPTIONS --safe --without-K #-}

module corpus_outcome where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A complete check contributes either an acceptance or a source rejection.
-- All other exits contribute incomplete evidence, including a zero exit
-- that lacks a success record for the requested file.
data Outcome : Set where
  accepted rejected incomplete : Outcome

classify : ℕ → Bool → Outcome
classify zero true = accepted
classify zero false = incomplete
classify (suc zero) valid = rejected
classify (suc (suc n)) valid = incomplete

acceptance-requires-success-record : ∀ code valid →
  classify code valid ≡ accepted → valid ≡ true
acceptance-requires-success-record zero true refl = refl
acceptance-requires-success-record zero false ()
acceptance-requires-success-record (suc zero) valid ()
acceptance-requires-success-record (suc (suc n)) valid ()

rejection-requires-source-status : ∀ code valid →
  classify code valid ≡ rejected → code ≡ 1
rejection-requires-source-status zero true ()
rejection-requires-source-status zero false ()
rejection-requires-source-status (suc zero) valid refl = refl
rejection-requires-source-status (suc (suc n)) valid ()
