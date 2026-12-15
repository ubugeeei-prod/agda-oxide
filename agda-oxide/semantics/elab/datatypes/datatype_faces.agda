{-# OPTIONS --safe --without-K #-}

module datatype_faces where

open import Agda.Builtin.Nat using (zero; suc; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The fixed_natural rule admits a successor chain only when its leaf
-- denotes a field introduced before the fresh interval coordinate.
data Term : Set where
  slot : ℕ → Term
  successor : Term → Term
  other : Term

fixed : ℕ → ℕ → Term → Bool
fixed first limit (slot i) with i < first
... | true = false
... | false = i < limit
fixed first limit (successor t) = fixed first limit t
fixed first limit other = false

prefix : ℕ → Term → Term
prefix zero t = t
prefix (suc n) t = successor (prefix n t)

prefix-preserves : ∀ n first limit t →
  fixed first limit (prefix n t) ≡ fixed first limit t
prefix-preserves zero first limit t = refl
prefix-preserves (suc n) first limit t = prefix-preserves n first limit t

admit-first : ∀ n → fixed 2 4 (prefix n (slot 2)) ≡ true
admit-first n = prefix-preserves n 2 4 (slot 2)

parameter : ∀ n → fixed 2 4 (prefix n (slot 1)) ≡ false
parameter n = prefix-preserves n 2 4 (slot 1)

interval : ∀ n → fixed 2 4 (prefix n (slot 4)) ≡ false
interval n = prefix-preserves n 2 4 (slot 4)
