{-# OPTIONS --safe --without-K #-}

module js_inline where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _+_)

-- A lifted definition takes the captured locals, then its argument. Its body
-- reads them by the numbers that they had where the lambda stood.
Env : Set
Env = Nat → Nat

pick : Bool → Nat → Nat → Nat
pick true x _ = x
pick false _ y = y

_[_↦_] : Env → Nat → Nat → Env
(env [ bound ↦ x ]) i = pick (i == bound) x (env i)

lifted : (Env → Nat) → Nat → Env → Nat → Nat
lifted body bound captured x = body (captured [ bound ↦ x ])

arrow : (Env → Nat) → Nat → Env → Nat → Nat
arrow body bound env x = body (env [ bound ↦ x ])

-- So the arrow function in place gives the value of a call over the same
-- locals, but not over others.
in-place : ∀ body bound env x → arrow body bound env x ≡ lifted body bound env x
in-place body bound env x = refl

other : arrow (λ env → env 0 + env 1) 1 (λ _ → 3) 4 ≡ 7
other = refl
