{-# OPTIONS --safe --without-K #-}

module operator_notations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- Insert the local operand at the open hole. An index past the
-- written operands places it at the end.
module Section (Operand : Set) (local : Operand) where
  insert : Nat → List Operand → List Operand
  insert zero xs = local ∷ xs
  insert (suc _) [] = local ∷ []
  insert (suc i) (x ∷ xs) = x ∷ insert i xs

  length : List Operand → Nat
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  one-more : ∀ i xs → length (insert i xs) ≡ suc (length xs)
  one-more zero xs = refl
  one-more (suc _) [] = refl
  one-more (suc i) (x ∷ xs) rewrite one-more i xs = refl

  remove : Nat → List Operand → List Operand
  remove _ [] = []
  remove zero (_ ∷ xs) = xs
  remove (suc i) (x ∷ xs) = x ∷ remove i xs

  position : Nat → List Operand → Nat
  position zero _ = zero
  position (suc _) [] = zero
  position (suc i) (_ ∷ xs) = suc (position i xs)

  preserves-order : ∀ i xs → remove (position i xs) (insert i xs) ≡ xs
  preserves-order zero xs = refl
  preserves-order (suc _) [] = refl
  preserves-order (suc i) (x ∷ xs) rewrite preserves-order i xs = refl
