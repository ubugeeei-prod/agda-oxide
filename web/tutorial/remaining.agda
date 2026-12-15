module remaining where

open import Agda.Builtin.Nat using (Nat; zero; suc)

decrement : Nat → Nat
decrement zero = zero
decrement (suc n) = n

sample : Nat
sample = decrement 3
