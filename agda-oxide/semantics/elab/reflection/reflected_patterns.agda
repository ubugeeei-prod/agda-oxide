{-# OPTIONS --safe --without-K #-}

module reflected_patterns where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

shift : ∀ m n → suc (m + n) ≡ m + suc n
shift zero n = refl
shift (suc m) n rewrite shift m n = refl

module _ {Name : Set} where

  length : List Name → ℕ
  length [] = zero
  length (_ ∷ names) = suc (length names)

  at : List Name → ℕ → Maybe Name
  at [] _ = nothing
  at (name ∷ _) zero = just name
  at (_ ∷ names) (suc position) = at names position

  -- A context lists the telescope's names innermost first.
  context : List Name → List Name → List Name
  context [] inner = inner
  context (name ∷ names) inner = context names (name ∷ inner)

  past : ∀ names inner index →
    at (context names inner) (length names + index) ≡ at inner index
  past [] inner index = refl
  past (name ∷ names) inner index rewrite shift (length names) index =
    past names (name ∷ inner) (suc index)

  -- The first name of a telescope is its variable with the largest index.
  outermost : ∀ name names →
    at (context (name ∷ names) []) (length names + 0) ≡ just name
  outermost name names = past names (name ∷ []) 0
