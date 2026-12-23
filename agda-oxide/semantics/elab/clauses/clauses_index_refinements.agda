{-# OPTIONS --safe --without-K #-}

module clauses_index_refinements where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A split on an indexed argument also determines a variable that was in scope
-- before it. The clause keeps the shape that the index gives the variable.
data Counter : ℕ → Set where
  finish : Counter zero
  step : {n : ℕ} → Counter n → Counter (suc n)

bound : {n : ℕ} → Counter n → ℕ
bound {n} _ = n

shape : {n : ℕ} (c : Counter (suc n)) → bound c ≡ suc n
shape (step _) = refl

-- An equation can also identify two variables.
data Same {A : Set} : A → A → Set where
  same : {x : A} → Same x x

transport : {A : Set} (P : A → Set) {x y : A} → Same x y → P x → P y
transport P same p = p

-- The shape witnesses descent: the recursive call is on the variable that the
-- index names, not on a field of the matched argument.
total : (n : ℕ) → Counter n → ℕ
total zero finish = zero
total (suc n) (step c) = suc (total n c)

total-is-index : (n : ℕ) (c : Counter n) → total n c ≡ n
total-is-index zero finish = refl
total-is-index (suc n) (step c) rewrite total-is-index n c = refl
