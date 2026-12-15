{-# OPTIONS --safe --without-K #-}

module conversion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; div-helper; mod-helper)

-- Decimal conversion of large naturals extracts groups of nine digits.
-- The middle groups of 10²⁷ + 7 are zeroes, each still nine digits wide.
low high : Nat → Nat
low n = mod-helper 0 999999999 n 999999999
high n = div-helper 0 999999999 n 999999999

number : Nat
number = 1000000000000000000000000007

units : low number ≡ 7
units = refl

second : low (high number) ≡ 0
second = refl

third : low (high (high number)) ≡ 0
third = refl

leading : high (high (high number)) ≡ 1
leading = refl
