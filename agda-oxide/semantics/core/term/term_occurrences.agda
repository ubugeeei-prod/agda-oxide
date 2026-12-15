{-# OPTIONS --safe --without-K #-}

module term_occurrences where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

-- A rigid occurrence dominates every visit under a metavariable.
data Occurrence : Set where
  absent under-meta rigid : Occurrence

record-use : Bool → Occurrence → Occurrence
record-use true _ = rigid
record-use false absent = under-meta
record-use false prior = prior

scan : List Bool → Occurrence → Occurrence
scan [] prior = prior
scan (x ∷ xs) prior = scan xs (record-use x prior)

rigid-persists : ∀ xs → scan xs rigid ≡ rigid
rigid-persists [] = refl
rigid-persists (true ∷ xs) = rigid-persists xs
rigid-persists (false ∷ xs) = rigid-persists xs

order-independent : ∀ x y prior →
  record-use x (record-use y prior) ≡ record-use y (record-use x prior)
order-independent true true prior = refl
order-independent true false prior = refl
order-independent false true prior = refl
order-independent false false prior = refl
