{-# OPTIONS --safe --without-K #-}

module signatures where

open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the active parameter of signature help: the arguments
-- written before the cursor, less one while the cursor is still inside the
-- last of them, capped at the last parameter. signatures_test.ml checks
-- the native replies; this model does not prove them.

min : Nat → Nat → Nat
min zero n = zero
min (suc m) zero = zero
min (suc m) (suc n) = suc (min m n)

data Cursor : Set where
  typing after-space : Cursor

active : (parameters written : Nat) → Cursor → Nat
active parameters written typing = min (parameters - 1) (written - 1)
active parameters written after-space = min (parameters - 1) written

min-le : ∀ m n → min m n ≡ min n m
min-le zero zero = refl
min-le zero (suc n) = refl
min-le (suc m) zero = refl
min-le (suc m) (suc n) rewrite min-le m n = refl

-- After the head and a space, the first parameter is active.
first : ∀ parameters → active (suc parameters) zero after-space ≡ zero
first zero = refl
first (suc parameters) = refl
