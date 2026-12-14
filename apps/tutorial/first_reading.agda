module first_reading where

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Readings : Nat → Set where
  nil  : Readings zero
  cons : {n : Nat} → Nat → Readings n → Readings (suc n)

first : {n : Nat} → Readings (suc n) → Nat
first (cons value rest) = value

sample : Nat
sample = first (cons 12 nil)
