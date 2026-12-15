{-# OPTIONS --safe --without-K #-}

module feature_input where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- After the header parser has checked the field values, the expectation
-- determines how many agda-error fields the case must have.
data Expectation : Set where
  accept reject : Expectation

valid : Expectation → Nat → Bool
valid accept zero = true
valid accept (suc n) = false
valid reject zero = false
valid reject (suc zero) = true
valid reject (suc (suc n)) = false

no-error-on-accept : ∀ count → valid accept count ≡ true → count ≡ zero
no-error-on-accept zero proof = refl

one-error-on-reject : ∀ count → valid reject count ≡ true → count ≡ suc zero
one-error-on-reject (suc zero) proof = refl
