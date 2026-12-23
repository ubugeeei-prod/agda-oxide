{-# OPTIONS --safe --without-K #-}

module float_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)

-- A test of [arity] numbers takes that many operands before its result.
module Tests (Type : Set) (float bool : Type) (arrow : Type → Type → Type) where

  replicate : Nat → List Type
  replicate zero = []
  replicate (suc n) = float ∷ replicate n

  signature : List Type → Type
  signature [] = bool
  signature (operand ∷ rest) = arrow operand (signature rest)

  predicate : signature (replicate 1) ≡ arrow float bool
  predicate = refl

  comparison : signature (replicate 2) ≡ arrow float (arrow float bool)
  comparison = refl
