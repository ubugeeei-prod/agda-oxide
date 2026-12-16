{-# OPTIONS --safe --without-K #-}

module input where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of how the input table merges a later entry for a known key:
-- the known candidates stay first, in their order, so the default
-- translation of an Agda key never changes when a TeX name is appended.
-- input_test.ml checks the native table; this model does not prove it.

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Merge {A : Set} (fresh : List A → List A → List A) where

  merge : List A → List A → List A
  merge known later = known ++ fresh known later

  -- The default translation of a known key is kept.
  first-kept : ∀ x xs later →
               merge (x ∷ xs) later ≡ x ∷ (xs ++ fresh (x ∷ xs) later)
  first-kept x xs later = refl

  -- Every known candidate keeps its position: the merge extends them.
  record Extends (known whole : List A) : Set where
    constructor extends
    field
      rest : List A
      split : whole ≡ known ++ rest

  extended : ∀ known later → Extends known (merge known later)
  extended known later = extends (fresh known later) refl
