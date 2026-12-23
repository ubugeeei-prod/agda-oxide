{-# OPTIONS --safe --without-K #-}

module metas_rigid_solutions where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An obligation covers a hole only if forcing its solution exposes that
-- hole. In the fragment below each application supplies one argument
-- and each lambda or clause binder consumes one. At a constructor, or
-- at a binder with no argument left, the index can ignore the tail.
module Coverage where
  data Head : Set where
    rigid : Head
    hole : ℕ → Head

  data Code : Set where
    unknown : Head → Code
    construct : Code
    supply : Code → Code
    bind : Code → Code

  expose : Code → ℕ → Head
  expose (unknown h) n = h
  expose construct n = rigid
  expose (supply c) n = expose c (suc n)
  expose (bind c) zero = rigid
  expose (bind c) (suc n) = expose c n

  data Skip : Code → ℕ → Set where
    made : ∀ {n} → Skip construct n
    waiting : ∀ {c} → Skip (bind c) zero
    pushed : ∀ {c n} → Skip c (suc n) → Skip (supply c) n
    consumed : ∀ {c n} → Skip c n → Skip (bind c) (suc n)

  no-hole : ∀ {c n} → Skip c n → expose c n ≡ rigid
  no-hole made = refl
  no-hole waiting = refl
  no-hole (pushed p) = no-hole p
  no-hole (consumed p) = no-hole p
