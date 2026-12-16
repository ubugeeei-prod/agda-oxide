{-# OPTIONS --safe --without-K #-}

module goal_display where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the print budget: each printed text spends its bytes, and a
-- print with nothing left shows the one-character ellipsis. The budget
-- never goes up while printing, so a session's printing is bounded.
-- goal_display_test.ml checks the native budget; this model does not
-- prove it.

record Printed : Set where
  constructor printed
  field
    width remaining : Nat

print : (remaining width : Nat) → Printed
print zero width = printed 1 zero
print (suc remaining) width = printed width (suc remaining - width)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

monus-≤ : ∀ m n → (m - n) ≤ m
monus-≤ zero zero = z≤n
monus-≤ zero (suc n) = z≤n
monus-≤ (suc m) zero = s≤s (monus-≤ m zero)
monus-≤ (suc m) (suc n) = step (monus-≤ m n)
  where
    step : ∀ {a b} → a ≤ b → a ≤ suc b
    step z≤n = z≤n
    step (s≤s p) = s≤s (step p)

-- Printing never raises the remaining budget.
spends : ∀ remaining width → Printed.remaining (print remaining width) ≤ remaining
spends zero width = z≤n
spends (suc remaining) width = monus-≤ (suc remaining) width
