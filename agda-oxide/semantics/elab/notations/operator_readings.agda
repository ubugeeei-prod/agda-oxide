{-# OPTIONS --safe --without-K #-}

module operator_readings where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- Some atoms can also be read as parts of operators. A reading chooses
-- which of them are parts, and every choice is tried.
module Readings (Atom : Set) where
  length : ∀ {A : Set} → List A → Nat
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  _++_ : ∀ {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  adjoin : Atom → List (List Atom) → List (List Atom)
  adjoin atom [] = []
  adjoin atom (parts ∷ rest) = (atom ∷ parts) ∷ adjoin atom rest

  subsets : List Atom → List (List Atom)
  subsets [] = [] ∷ []
  subsets (atom ∷ rest) = subsets rest ++ adjoin atom (subsets rest)

  twice^ : Nat → Nat
  twice^ zero = 1
  twice^ (suc n) = twice^ n + twice^ n

  length-++ : ∀ {A : Set} (xs ys : List A) →
    length (xs ++ ys) ≡ length xs + length ys
  length-++ [] ys = refl
  length-++ (x ∷ xs) ys rewrite length-++ xs ys = refl

  length-adjoin : ∀ atom choices → length (adjoin atom choices) ≡ length choices
  length-adjoin atom [] = refl
  length-adjoin atom (_ ∷ rest) rewrite length-adjoin atom rest = refl

  -- The number of readings doubles with each such atom, so a bound on the
  -- atoms bounds the parses.
  count : ∀ atoms → length (subsets atoms) ≡ twice^ (length atoms)
  count [] = refl
  count (atom ∷ rest)
    rewrite length-++ (subsets rest) (adjoin atom (subsets rest))
          | length-adjoin atom (subsets rest)
          | count rest = refl

  four : ∀ a b c d → length (subsets (a ∷ b ∷ c ∷ d ∷ [])) ≡ 16
  four a b c d = refl
