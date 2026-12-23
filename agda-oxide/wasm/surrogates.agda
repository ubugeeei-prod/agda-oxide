{-# OPTIONS --safe --without-K #-}

module surrogates where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)

private
  right-zero : ∀ n → n + zero ≡ n
  right-zero zero = refl
  right-zero (suc n) rewrite right-zero n = refl

  right-suc : ∀ n m → n + suc m ≡ suc (n + m)
  right-suc zero m = refl
  right-suc (suc n) m rewrite right-suc n m = refl

  cancel : ∀ n offset → (n + offset) - offset ≡ n
  cancel n zero = right-zero n
  cancel n (suc offset) rewrite right-suc n offset = cancel n offset

-- A pair holds the top and the bottom ten bits of a code point less 0x10000.
high-of low-of : Nat → Nat
high-of top = top + 55296
low-of bottom = bottom + 56320

combine : Nat → Nat → Nat
combine high low = (high - 55296) * 1024 + (low - 56320) + 65536

-- Combining the two halves gives back the code point, whatever the bits.
combines : ∀ top bottom →
  combine (high-of top) (low-of bottom) ≡ top * 1024 + bottom + 65536
combines top bottom rewrite cancel top 55296 | cancel bottom 56320 = refl
