{-# OPTIONS --safe --without-K #-}

module lambda_trees where

open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A tree binds variables, splits on one of them, and ends in terms. Each
-- branch of a split binds the fields of its constructor.

data Tree (Term : Set) : Set where
  unreachable : Tree Term
  body : Term → Tree Term
  bind : Tree Term → Tree Term
  bound : Term → Tree Term → Tree Term
  split : (first second : Tree Term) → Tree Term

-- Rewrite the terms, given the number of binders above each.
map-terms : ∀ {A B} → (ℕ → A → B) → ℕ → Tree A → Tree B
map-terms f inner unreachable = unreachable
map-terms f inner (body term) = body (f inner term)
map-terms f inner (bind rest) = bind (map-terms f (suc inner) rest)
map-terms f inner (bound term rest) =
  bound (f inner term) (map-terms f (suc inner) rest)
map-terms f inner (split first second) =
  split (map-terms f inner first) (map-terms f (suc inner) second)

-- Unchanged terms leave the tree unchanged.
map-identity : ∀ {A} inner (tree : Tree A) →
  map-terms (λ _ term → term) inner tree ≡ tree
map-identity inner unreachable = refl
map-identity inner (body term) = refl
map-identity inner (bind rest) rewrite map-identity (suc inner) rest = refl
map-identity inner (bound term rest)
  rewrite map-identity (suc inner) rest = refl
map-identity inner (split first second)
  rewrite map-identity inner first | map-identity (suc inner) second = refl

-- Two passes see each term below the same number of binders as one does.
map-compose : ∀ {A B C} (g : ℕ → B → C) (f : ℕ → A → B) inner tree →
  map-terms g inner (map-terms f inner tree)
    ≡ map-terms (λ depth term → g depth (f depth term)) inner tree
map-compose g f inner unreachable = refl
map-compose g f inner (body term) = refl
map-compose g f inner (bind rest) rewrite map-compose g f (suc inner) rest = refl
map-compose g f inner (bound term rest)
  rewrite map-compose g f (suc inner) rest = refl
map-compose g f inner (split first second)
  rewrite map-compose g f inner first | map-compose g f (suc inner) second = refl

-- Literal splits, index refinements, and visit limits are covered by the
-- executable cases.
