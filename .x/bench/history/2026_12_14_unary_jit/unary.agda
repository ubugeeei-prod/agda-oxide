{-# OPTIONS --safe --without-K #-}

module unary where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The sample Agda program and the natural-number checksum of a run.
triangle : Nat → Nat
triangle n = n * suc n

cost : Nat → Nat → Nat
cost x y = 3 * x + 2 * y

sample : Nat → Nat
sample n = cost (triangle n) (suc n) - 7

batch : Nat → Nat
batch zero = zero
batch (suc n) = batch n + sample n

checksum : Nat → Nat → Nat
checksum rounds inputs = rounds * batch inputs

-- The preparation-only input exercises truncated subtraction.
prepare : ∀ rounds → checksum rounds 1 ≡ zero
prepare zero = refl
prepare (suc rounds) = prepare rounds

first-positive : sample 1 ≡ 3
first-positive = refl

one-more-batch : ∀ rounds inputs →
  checksum (suc rounds) inputs ≡ batch inputs + checksum rounds inputs
one-more-batch rounds inputs = refl
