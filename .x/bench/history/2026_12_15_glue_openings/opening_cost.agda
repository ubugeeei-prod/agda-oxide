{-# OPTIONS --safe --without-K #-}

module opening_cost where

open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each group starts with an ordinary call. Charge the preparation
-- even in a group with zero opportunities to reuse the result.
calls : Nat → Nat → Nat
calls groups extra = groups * suc extra

ordinary : calls 262144 0 ≡ 262144
ordinary = refl

short : calls 65536 3 ≡ 262144
short = refl

medium : calls 8192 31 ≡ 262144
medium = refl

long : calls 256 1023 ≡ 262144
long = refl
