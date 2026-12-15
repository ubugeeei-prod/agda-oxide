{-# OPTIONS --safe --without-K #-}

module pair_cost where

open import Agda.Builtin.Nat using (Nat; suc; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A group consists of one training pair and the remaining hot pairs.
-- Each side is opened exactly once, including during training.
openings : Nat → Nat → Nat
openings groups hot = 2 * (groups * suc hot)

cold : openings 262144 0 ≡ 524288
cold = refl

short : openings 65536 3 ≡ 524288
short = refl

medium : openings 8192 31 ≡ 524288
medium = refl

long : openings 256 1023 ≡ 524288
long = refl
