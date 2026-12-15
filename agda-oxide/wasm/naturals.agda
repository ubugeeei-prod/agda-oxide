{-# OPTIONS --safe --without-K #-}

module naturals where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_-_)
open import wasm_emit using (representation; small; word; two63; small-limit)

-- Recompute the representation after monus, including saturation at zero.
big-to-word : representation (two63 - 2) ≡ word
big-to-word = refl

word-to-small : representation (small-limit - 2) ≡ small
word-to-small = refl

saturating : representation (small-limit - 1073741823) ≡ small
saturating = refl
