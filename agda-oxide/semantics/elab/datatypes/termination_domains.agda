{-# OPTIONS --safe --without-K #-}

module termination_domains where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- An index of a constructor's target can be one of its fields. Matching on a
-- variable whose type fixes that index then solves the field.
data Vector (A : Set) : Nat → Set where
  [] : Vector A zero
  cons : ∀ {n} → A → Vector A n → Vector A (suc n)

data Bounded : Nat → Set where
  below : ∀ n → Bounded n

-- The field of [below] is an alias of the parameter [k], and not a variable
-- of its own.
field-alias : ∀ {k} → Bounded k → Nat
field-alias (below n) = n

alias-is-index : ∀ {k} (b : Bounded k) → field-alias b ≡ k
alias-is-index (below n) = refl

-- A call on the solved field descends exactly when one on the index does.
data _<_ : Nat → Nat → Set where
  base : ∀ {n} → n < suc n
  step : ∀ {m n} → m < n → m < suc n

descends : ∀ {k} (b : Bounded k) → field-alias b < suc k
descends b rewrite alias-is-index b = base

length : ∀ {A n} → Vector A n → Nat
length [] = zero
length (cons x xs) = suc (length xs)

length-is-index : ∀ {A n} (xs : Vector A n) → length xs ≡ n
length-is-index [] = refl
length-is-index (cons x xs) rewrite length-is-index xs = refl
