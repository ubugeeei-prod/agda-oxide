{-# OPTIONS --safe --without-K #-}

module eval_projection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- Constructor fields are stored newest first. A field stays at the
-- index given by the number of later fields, regardless of its value
-- or the fields that precede it in the constructor telescope.
module Fields (Value : Set) where
  length : List Value → ℕ
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  prepend : List Value → List Value → List Value
  prepend [] ys = ys
  prepend (x ∷ xs) ys = x ∷ prepend xs ys

  lookup : ℕ → List Value → Maybe Value
  lookup i [] = nothing
  lookup zero (x ∷ xs) = just x
  lookup (suc i) (x ∷ xs) = lookup i xs

  select : ∀ later x earlier →
    lookup (length later) (prepend later (x ∷ earlier)) ≡ just x
  select [] x earlier = refl
  select (_ ∷ later) x earlier = select later x earlier

  outside : ∀ xs → lookup (length xs) xs ≡ nothing
  outside [] = refl
  outside (_ ∷ xs) = outside xs
