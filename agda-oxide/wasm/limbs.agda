{-# OPTIONS --safe --without-K #-}

module limbs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import wasm_emit using (add-limbs; sub-limbs; value)

-- A fourth limb is needed when the carry crosses three full limbs.
full next : List Nat
full = 4294967295 ∷ 4294967295 ∷ 4294967295 ∷ []
next = 0 ∷ 0 ∷ 0 ∷ 1 ∷ []

carry : add-limbs 4 0 full (1 ∷ []) ≡ next
carry = refl

borrow : value (sub-limbs 4 0 next (1 ∷ [])) ≡ value full
borrow = refl
