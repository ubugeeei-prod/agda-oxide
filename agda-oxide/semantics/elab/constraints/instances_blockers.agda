{-# OPTIONS --safe --without-K #-}

module instances_blockers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

data Term : Set where
  leaf : ℕ → Term
  meta : ℕ → Term
  node : Term → Term → Term

data Value : Set where
  leaf : ℕ → Value
  node : Value → Value → Value

read : (ℕ → Value) → Term → Value
read σ (leaf n) = leaf n
read σ (meta m) = σ m
read σ (node s t) = node (read σ s) (read σ t)

-- The metavariables that a side of an equation waits on.
data Blocks (m : ℕ) : Term → Set where
  here : Blocks m (meta m)
  left : ∀ {s t} → Blocks m s → Blocks m (node s t)
  right : ∀ {s t} → Blocks m t → Blocks m (node s t)

-- If a trial solves none of them, the side reads as it did before, and the
-- equation need not be compared again.
unchanged : ∀ {σ τ} t → (∀ {m} → Blocks m t → σ m ≡ τ m) →
            read σ t ≡ read τ t
unchanged (leaf n) same = refl
unchanged (meta m) same = same here
unchanged (node s t) same
  rewrite unchanged s (λ p → same (left p))
        | unchanged t (λ p → same (right p)) = refl
