{-# OPTIONS --safe --without-K #-}

module notation where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Holes of an operator name

-- A name alternates holes and name parts, so n parts enclose n ∸ 1 inner
-- holes; a leading and a trailing hole are counted separately.

⌊_⌋ : Bool → ℕ
⌊ false ⌋ = 0
⌊ true ⌋ = 1

holes : (leading trailing : Bool) (parts : ℕ) → ℕ
holes l t zero = 0
holes l t (suc n) = n + ⌊ l ⌋ + ⌊ t ⌋

_ : holes true true 1 ≡ 2 -- _+_
_ = refl

_ : holes false true 3 ≡ 3 -- if_then_else_
_ = refl

_ : holes false false 2 ≡ 1 -- [_]
_ = refl

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

-- A closed operator takes exactly its inner holes.
closed-holes : ∀ n → holes false false (suc n) ≡ n
closed-holes n rewrite +-zero n | +-zero n = refl

+-one : ∀ n → n + 1 ≡ suc n
+-one zero = refl
+-one (suc n) rewrite +-one n = refl

-- An infix operator takes two more arguments than the closed operator with
-- the same parts: its two outer operands.
infix-holes : ∀ n → holes true true (suc n) ≡ suc (suc (holes false false (suc n)))
infix-holes n rewrite +-zero n | +-zero n | +-one n | +-one n = refl
