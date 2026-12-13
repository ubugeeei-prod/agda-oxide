{-# OPTIONS --safe --without-K #-}

module natural_cases where

import Agda.Builtin.Nat as N
open import Agda.Builtin.Equality using (_≡_; refl)

score : N.Nat → N.Nat → N.Nat
score x N.zero = N._*_ x x
score x (N.suc y) = N._+_ x (N._*_ 3 y)

sample : N.Nat → N.Nat
sample n = score (N.suc n) (N._-_ n 2047)

last-square : sample 2047 ≡ 4194304
last-square = refl

first-linear : sample 2048 ≡ 2049
first-linear = refl

last-linear : sample 4095 ≡ 10237
last-linear = refl

batch : N.Nat → N.Nat
batch N.zero = N.zero
batch (N.suc n) = N._+_ (batch n) (sample n)

checksum : N.Nat → N.Nat → N.Nat
checksum rounds inputs = N._*_ rounds (batch inputs)

one-more-batch : ∀ rounds inputs →
  checksum (N.suc rounds) inputs ≡ N._+_ (batch inputs) (checksum rounds inputs)
one-more-batch rounds inputs = refl
