{-# OPTIONS --safe --without-K #-}

module eval_limits where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans)

-- Each live slot carries an exclusive upper bound for its free levels.
-- A skipped slot cannot be used to construct a Live witness. This assumes
-- the syntax analysis marks every read, including under binders.
module TransportScope where
  larger : ℕ → ℕ → ℕ
  larger zero n = n
  larger (suc m) zero = suc m
  larger (suc m) (suc n) = suc (larger m n)

  first : ∀ m n → m ≤ larger m n
  first zero _ = z≤n
  first (suc m) zero = ≤-refl (suc m)
  first (suc m) (suc n) = s≤s (first m n)

  second : ∀ m n → n ≤ larger m n
  second zero n = ≤-refl n
  second (suc m) zero = z≤n
  second (suc m) (suc n) = s≤s (second m n)

  bound : List (Maybe ℕ) → ℕ
  bound [] = zero
  bound (nothing ∷ xs) = bound xs
  bound (just n ∷ xs) = larger n (bound xs)

  data Live (i : ℕ) : List (Maybe ℕ) → Set where
    read : ∀ {n xs} → suc i ≤ n → Live i (just n ∷ xs)
    next : ∀ {x xs} → Live i xs → Live i (x ∷ xs)

  fresh : ∀ {i xs} → Live i xs → suc i ≤ bound xs
  fresh (read {n} {xs} p) = ≤-trans p (first n (bound xs))
  fresh (next {nothing} p) = fresh p
  fresh (next {just n} {xs} p) = ≤-trans (fresh p) (second n (bound xs))

  -- A completed subtree stores its own bound, independent of the bound
  -- accumulated while inspecting siblings in a previous traversal.
  merge-fresh : ∀ previous {i xs saved} → Live i xs → saved ≡ bound xs →
    suc i ≤ larger previous saved
  merge-fresh previous {xs = xs} live refl =
    ≤-trans (fresh live) (second previous (bound xs))

-- A retained call applies a closed definition to its arguments. Each
-- argument contributes its own bound. If every free level of the image
-- is read through some argument, the argument bounds bound the image,
-- so a live traversal need not force the call. The closedness premise
-- states what the evaluator relies on; it is not derived here.
module RetainedCallBounds
  (Value : Set)
  (Free : ℕ → Value → Set)
  (image : List (Maybe ℕ) → Value)
  (closed : ∀ {i arguments} → Free i (image arguments) →
    TransportScope.Live i arguments)
  where
  open TransportScope using (bound; fresh)

  argument-bound : ∀ {i arguments} → Free i (image arguments) →
    suc i ≤ bound arguments
  argument-bound free = fresh (closed free)
