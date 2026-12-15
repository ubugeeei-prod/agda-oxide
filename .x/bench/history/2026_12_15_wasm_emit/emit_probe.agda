{-# OPTIONS --safe --without-K #-}

module emit_probe where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)

-- Every input schedules both string representations in each round.
jobs : Nat → Nat
jobs zero = zero
jobs (suc inputs) = suc (suc (jobs inputs))

two-per-input : (inputs : Nat) → jobs inputs ≡ inputs * 2
two-per-input zero = refl
two-per-input (suc n) rewrite two-per-input n = refl

timed-batch : 60 * jobs 4 ≡ 480
timed-batch = refl
