{-# OPTIONS --safe --without-K #-}

module local_declarations where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The use of local declarations is checked early when a declaration waits
-- for it, and otherwise after them. [checks] counts how often it is checked.
module Use (Result : Set) (check : Result) where

  record State : Set where
    constructor state
    field
      result : Maybe Result
      checks : ℕ

  start : State
  start = state nothing 0

  early : State → State
  early (state nothing n) = state (just check) (suc n)
  early (state (just r) n) = state (just r) n

  record Finished : Set where
    constructor finished
    field
      value : Result
      total : ℕ

  finish : State → Finished
  finish (state nothing n) = finished check (suc n)
  finish (state (just r) n) = finished r n

  requests : ℕ → State → State
  requests zero s = s
  requests (suc n) s = requests n (early s)

  settled : ∀ n r k → requests n (state (just r) k) ≡ state (just r) k
  settled zero r k = refl
  settled (suc n) r k = settled n r k

  -- The use is checked exactly once, however many declarations wait for it.
  once : ∀ n → finish (requests n start) ≡ finished check 1
  once zero = refl
  once (suc n) rewrite settled n check 1 = refl

-- Scoping, shadowing, and deferred types are covered by the executable cases.
