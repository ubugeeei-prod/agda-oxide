{-# OPTIONS --safe --without-K #-}

module sizes_solutions where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Sizes extended with a greatest one, which is its own successor.
data Size : Set where
  finite : ℕ → Size
  ∞ : Size

↑ : Size → Size
↑ (finite n) = finite (suc n)
↑ ∞ = ∞

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

data _⊑_ : Size → Size → Set where
  below : ∀ {m n} → m ≤ n → finite m ⊑ finite n
  top : ∀ {s} → s ⊑ ∞

-- A side is a metavariable plus successors. Taking ∞ for every
-- metavariable of a cluster satisfies all its comparisons.
record Side : Set where
  constructor _plus_
  field
    meta offset : ℕ

add : ℕ → Size → Size
add zero s = s
add (suc n) s = ↑ (add n s)

read : (ℕ → Size) → Side → Size
read σ (meta plus offset) = add offset (σ meta)

record Constraint : Set where
  constructor _≼_
  field
    left right : Side

data Satisfied (σ : ℕ → Size) : List Constraint → Set where
  done : Satisfied σ []
  step : ∀ {l r rest} → read σ l ⊑ read σ r → Satisfied σ rest →
         Satisfied σ ((l ≼ r) ∷ rest)

add-∞ : ∀ n → add n ∞ ≡ ∞
add-∞ zero = refl
add-∞ (suc n) rewrite add-∞ n = refl

default : ∀ constraints → Satisfied (λ _ → ∞) constraints
default [] = done
default ((l ≼ (_ plus offset)) ∷ rest) = step above (default rest)
  where
  above : read (λ _ → ∞) l ⊑ add offset ∞
  above rewrite add-∞ offset = top
