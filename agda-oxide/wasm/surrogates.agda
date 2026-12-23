{-# OPTIONS --safe --without-K #-}

module surrogates where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_; _-_; _*_)

-- A pair holds the top and the bottom ten bits of a code point less 0x10000.
high-of low-of : Nat → Nat
high-of top = 55296 + top
low-of bottom = 56320 + bottom

combine : Nat → Nat → Nat
combine high low = (high - 55296) * 1024 + (low - 56320) + 65536

-- Combining the two halves gives back the code point, whatever the bits.
combines : ∀ top bottom →
  combine (high-of top) (low-of bottom) ≡ top * 1024 + bottom + 65536
combines top bottom = refl
