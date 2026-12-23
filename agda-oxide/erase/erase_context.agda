{-# OPTIONS --safe --without-K #-}

module erase_context where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

member : Nat → List Nat → Bool
either : Bool → Bool → Bool

either true _ = true
either false b = b

member _ [] = false
member id (x ∷ xs) = either (id == x) (member id xs)

-- [enqueue] queues a definition the first time that something reaches it.
enqueue : Nat → List Nat → List Nat
add : Bool → Nat → List Nat → List Nat

enqueue id queued = add (member id queued) id queued

add true _ queued = queued
add false id queued = id ∷ queued

self : ∀ n → (n == n) ≡ true
self zero = refl
self (suc n) = self n

-- Reaching a definition again changes nothing, so it is lowered once.
once : ∀ id queued → enqueue id (enqueue id queued) ≡ enqueue id queued
once id queued with member id queued in known
... | true rewrite known = refl
... | false rewrite self id = refl
