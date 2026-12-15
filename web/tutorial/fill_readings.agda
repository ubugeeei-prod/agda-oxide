module fill_readings where

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Readings : Nat → Set where
  nil  : Readings zero
  cons : {n : Nat} → Nat → Readings n → Readings (suc n)

fill : (n : Nat) → Nat → Readings n
fill zero value = nil
fill (suc n) value = cons value (fill n value)

sample : Readings 3
sample = fill 3 12
