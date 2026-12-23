{-# OPTIONS --safe --without-K #-}

module clauses_normalization where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- The patterns of a row, read from left to right. A constructor holds those
-- of its fields.
data Pattern (A : Set) : Set where
  leaf : A → Pattern A
  constructed : List (Pattern A) → Pattern A

mutual
  leaves : ∀ {A : Set} → Pattern A → List A
  leaves (leaf a) = a ∷ []
  leaves (constructed fields) = all-leaves fields

  all-leaves : ∀ {A : Set} → List (Pattern A) → List A
  all-leaves [] = []
  all-leaves (p ∷ ps) = leaves p ++ all-leaves ps

all-leaves-++ : ∀ {A : Set} (ps qs : List (Pattern A)) →
  all-leaves (ps ++ qs) ≡ all-leaves ps ++ all-leaves qs
all-leaves-++ [] qs = refl
all-leaves-++ (p ∷ ps) qs
  rewrite all-leaves-++ ps qs
        | ++-assoc (leaves p) (all-leaves ps) (all-leaves qs) = refl

-- Putting the fields where the constructor pattern stood keeps the order in
-- which splits are chosen.
in-place : ∀ {A : Set} (earlier fields later : List (Pattern A)) →
  all-leaves (earlier ++ (constructed fields ∷ later))
    ≡ all-leaves (earlier ++ (fields ++ later))
in-place earlier fields later
  rewrite all-leaves-++ earlier (constructed fields ∷ later)
        | all-leaves-++ earlier (fields ++ later)
        | all-leaves-++ fields later = refl
