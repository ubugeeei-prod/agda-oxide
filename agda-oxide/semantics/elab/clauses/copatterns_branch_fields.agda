{-# OPTIONS --safe --without-K #-}

module copatterns_branch_fields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A clause gives the first or the second field in the branch of a constructor.
data Clause : Set where
  first second : Nat → Clause

-- A complete run gives the first field of a branch and then its second.
runs : List Nat → List Clause
runs [] = []
runs (c ∷ branches) = first c ∷ second c ∷ runs branches

branches : List Clause → List Nat
branches [] = []
branches (first c ∷ clauses) = c ∷ branches clauses
branches (second _ ∷ clauses) = branches clauses

-- The clauses determine the branches, so splitting before the fields loses
-- none and repeats none.
branches-of-runs : ∀ cs → branches (runs cs) ≡ cs
branches-of-runs [] = refl
branches-of-runs (c ∷ cs) rewrite branches-of-runs cs = refl

-- The second field of a dependent pair is checked at the first field of the
-- same branch.
data Side : Set where
  left right : Side

module Dependent (A : Side → Set) (B : ∀ s → A s → Set)
  (a : ∀ s → A s) (b : ∀ s → B s (a s)) where

  pair : ∀ s → Σ (A s) (B s)
  fst (pair left) = a left
  snd (pair left) = b left
  fst (pair right) = a right
  snd (pair right) = b right

  first-field : ∀ s → fst (pair s) ≡ a s
  first-field left = refl
  first-field right = refl
