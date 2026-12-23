{-# OPTIONS --safe --without-K #-}

module termination_instances where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A solved instance keeps both the term that search found and a value that
-- has unfolded the calls in it.
data Term (Name Value : Set) : Set where
  definition : Name → Term Name Value
  apply : Term Name Value → Term Name Value → Term Name Value
  instance-goal : Term Name Value → Value → Term Name Value

module Meaning {Name Value : Set}
  (define : Name → Value) (_·_ : Value → Value → Value) where

  evaluate : Term Name Value → Value
  evaluate (definition n) = define n
  evaluate (apply f x) = evaluate f · evaluate x
  evaluate (instance-goal found value) = value

  data Sound : Term Name Value → Set where
    sound-definition : ∀ {n} → Sound (definition n)
    sound-apply : ∀ {f x} → Sound f → Sound x → Sound (apply f x)
    sound-instance : ∀ {found value} → Sound found → evaluate found ≡ value →
      Sound (instance-goal found value)

  restore : Term Name Value → Term Name Value
  restore (definition n) = definition n
  restore (apply f x) = apply (restore f) (restore x)
  restore (instance-goal found value) = restore found

  -- Showing the found terms exposes their calls without changing what the
  -- clause means.
  restore-sound : ∀ {t} → Sound t → evaluate (restore t) ≡ evaluate t
  restore-sound sound-definition = refl
  restore-sound (sound-apply p q)
    rewrite restore-sound p | restore-sound q = refl
  restore-sound (sound-instance p refl) = restore-sound p
