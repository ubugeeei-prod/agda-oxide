{-# OPTIONS --safe --without-K #-}

module termination_branches where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module HiddenIndex where
  data Counter : ℕ → Set where
    finish : Counter zero
    step : {n : ℕ} → Counter n → Counter (suc n)

  copy : {n : ℕ} → Counter n → Counter n
  copy x = x

  -- Matching step gives the caller index suc n. The recursive call has n
  -- even though its explicit argument is an application.
  count : {n : ℕ} → Counter n → ℕ
  count finish = zero
  count (step rest) = suc (count (copy rest))

  example : count (step (step finish)) ≡ 2
  example = refl

module LiteralIndex where
  data Entry : ℕ → Set where
    low : Entry 0
    high : Entry 1_000_000_000

  value : (n : ℕ) → Entry n → ℕ
  value .0 low = 0
  value .1_000_000_000 high = value 0 low

  descends : value 1_000_000_000 high ≡ 0
  descends = refl

module InlineContinuation where
  pass : ℕ → (ℕ → ℕ) → ℕ
  pass x k = k x
  {-# INLINE pass #-}

  -- The first branch uses earlier definitions under nested lambdas.
  -- The other branch's continuation captures a recursive local value.
  lower : ℕ → ℕ
  lower zero = pass zero λ x → pass x λ y → y
  lower (suc n) using p ← lower n = pass n λ x → pass p λ y → y

  example : lower 2 ≡ zero
  example = refl
