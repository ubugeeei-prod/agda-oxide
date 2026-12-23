{-# OPTIONS --safe --without-K #-}

module tc_messages where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _<_) renaming (Nat to ℕ)

-- The bytes that the trace has used and those a new message costs.
record Trace : Set where
  constructor trace
  field used : ℕ

charge : (budget : ℕ) → Trace → ℕ → Trace
charge budget (trace used) cost with (budget - used) < cost
... | true = trace budget
... | false = trace (used + cost)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

reflexive : ∀ n → n ≤ n
reflexive zero = z≤n
reflexive (suc n) = s≤s (reflexive n)

not-above : ∀ m n → (m < n) ≡ false → n ≤ m
not-above m zero _ = z≤n
not-above (suc m) (suc n) eq = s≤s (not-above m n eq)

fits : ∀ {used budget cost} → used ≤ budget → cost ≤ (budget - used) →
  (used + cost) ≤ budget
fits z≤n cost = cost
fits (s≤s used) cost = s≤s (fits used cost)

-- The trace never retains more than its budget.
bounded : ∀ budget used cost → used ≤ budget →
  Trace.used (charge budget (trace used) cost) ≤ budget
bounded budget used cost below with (budget - used) < cost in over
... | true = reflexive budget
... | false = fits below (not-above (budget - used) cost over)
