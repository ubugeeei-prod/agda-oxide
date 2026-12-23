{-# OPTIONS --safe --without-K #-}

module declarations where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

open import block_instances public using (module InstanceScope)
open import declaration_order public using
  (size; signatures; bodies; +-suc; phases-cover; _∧_; not; all
  ; signatures-only; bodies-only)
open import declaration_modules public using
  (module Input; module Opening; qualified-next; selected-value)
open import clause_modules public using
  (increment; module Capture; captured-next; zero-branch; successor-branch
  ; module ZeroBranch; module SuccessorBranch; fixed-argument-omitted
  ; earlier-module-in-scope; remaining-argument-exposed)
open import declaration_lambdas public using
  (module GeneralizedClause; module LambdaOperands)
open import lambda_captures public using
  (module LambdaCaptures; module CaptureThinning)

module RecursiveWhere where
  add : ℕ → ℕ → ℕ
  add k = go where go = λ where
    zero → k
    (suc n) → suc (go n)

  base : ∀ k → add k zero ≡ k
  base k = refl

  step : ∀ k n → add k (suc n) ≡ suc (add k n)
  step k n = refl

  twice : ℕ → ℕ
  twice = go where
    open import Agda.Builtin.Nat using () renaming (suc to next)
    go = λ where
      zero → zero
      (suc n) → next (next (go n))

  twice-step : ∀ n → twice (suc n) ≡ suc (suc (twice n))
  twice-step n = refl

module LocalApplication where
  apply : {A : Set} → (A → A) → A → A
  apply f x = f x

  advance : ℕ → ℕ
  advance n = apply step n
    where
    step : _
    step x = suc x

  computes : ∀ n → advance n ≡ suc n
  computes n = refl
