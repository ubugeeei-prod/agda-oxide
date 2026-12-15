{-# OPTIONS --safe --without-K #-}

module lower where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A tail call evaluates both arguments in the old environment. A
-- sequential update of the two locals would lose the first argument.
swap : Nat → Nat → Nat → Nat
swap zero x y = x
swap (suc n) x y = swap n y x

two-swaps : (n x y : Nat) → swap (suc (suc n)) x y ≡ swap n x y
two-swaps n x y = refl

odd-swaps : (x y : Nat) → swap 7 x y ≡ y
odd-swaps x y = refl
