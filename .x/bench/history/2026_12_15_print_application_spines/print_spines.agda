{-# OPTIONS --safe --without-K #-}

module print_spines where

open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)

data Family (a b c d e f g h : Nat) : Set where
  point : Family a b c d e f g h

at-zero : Family zero zero zero zero zero zero zero zero
at-zero = point

at-one-index : (x : Nat) → Family x x x x x x x x
at-one-index x = point

check : at-one-index zero ≡ at-zero
check = refl
