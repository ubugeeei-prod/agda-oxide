{-# OPTIONS --safe --without-K #-}

module block_names where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- A name, a keyword block, or a record that completes a signature with an
-- optional constructor.
data Declaration : Set where
  signature : Nat → Declaration
  block : List Declaration → Declaration
  completed : (record′ constructor′ : Nat) → Declaration

_++_ : List Nat → List Nat → List Nat
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

mutual
  declared : List Declaration → List Nat
  declared [] = []
  declared (d ∷ ds) = declared₁ d ++ declared ds

  declared₁ : Declaration → List Nat
  declared₁ (signature name) = name ∷ []
  declared₁ (block ds) = declared ds
  declared₁ (completed _ c) = c ∷ []

++-identity : ∀ xs → xs ++ [] ≡ xs
++-identity [] = refl
++-identity (x ∷ xs) rewrite ++-identity xs = refl

-- A keyword block declares its names in the block around it.
block-transparent : ∀ ds → declared (block ds ∷ []) ≡ declared ds
block-transparent ds = ++-identity (declared ds)

-- Completing a record declares its constructor, not the record again.
completes : ∀ r c → declared (signature r ∷ completed r c ∷ []) ≡ r ∷ c ∷ []
completes r c = refl
