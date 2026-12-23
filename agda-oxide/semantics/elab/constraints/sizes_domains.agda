{-# OPTIONS --safe --without-K #-}

module sizes_domains where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

data _<_ : ℕ → ℕ → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

data ⊥ : Set where

record Below (n : ℕ) : Set where
  constructor below
  field
    size : ℕ
    smaller : size < n

-- The sizes below a successor always include zero. Those below a variable
-- have a member exactly when the variable is positive.
inhabited : ∀ n → Below (suc n)
inhabited n = below zero z<s

empty : Below zero → ⊥
empty (below _ ())

data Positive : ℕ → Set where
  positive : ∀ {n} → Positive (suc n)

needs-positive : ∀ {n} → Below n → Positive n
needs-positive (below _ z<s) = positive
needs-positive (below _ (s<s _)) = positive

-- A later variable j below i already shows that i is positive.
from-context : ∀ {i j} → j < i → Below i
from-context {suc i} _ = inhabited i
