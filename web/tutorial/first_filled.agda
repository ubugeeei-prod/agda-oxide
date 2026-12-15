module first_filled where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Readings : Nat → Set where
  nil  : Readings zero
  cons : {n : Nat} → Nat → Readings n → Readings (suc n)

first : {n : Nat} → Readings (suc n) → Nat
first (cons value rest) = value

fill : (n : Nat) → Nat → Readings n
fill zero value = nil
fill (suc n) value = cons value (fill n value)

first-filled : (n value : Nat) → first (fill (suc n) value) ≡ value
first-filled n value = refl
