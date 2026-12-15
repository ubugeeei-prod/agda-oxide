{-# OPTIONS --safe --without-K #-}

module termination_reduction where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import termination_compare using (_<_; fix)

------------------------------------------------------------------------
-- Reducing away a call whose arguments select a non-recursive clause

-- Agda's termination checker replaces a call to a function of the
-- component by the right side of the clause its arguments select, when
-- that clause mentions no function of the component (decision 0592). In
--   f zero = 0; f (suc zero) = 0; f (suc (suc n)) = f 0
-- the call `f 0` selects `f zero = 0`. The function defined without the
-- call, by recursion on proper parts, satisfies every clause, the one with
-- the call included, so the definition with the call denotes it. This is a
-- specification example, not a proof that termination.ml reduces only such
-- calls.

module ReduceAway where
  step : ∀ x → (∀ y → y < x → ℕ) → ℕ
  step zero _ = 0
  step (suc zero) _ = 0
  step (suc (suc n)) _ = 0

  f : ℕ → ℕ
  f = fix (λ _ → ℕ) step

  f-zero : f zero ≡ 0
  f-zero = refl

  f-one : f (suc zero) ≡ 0
  f-one = refl

  f-call : ∀ n → f (suc (suc n)) ≡ f zero
  f-call n = refl

------------------------------------------------------------------------
