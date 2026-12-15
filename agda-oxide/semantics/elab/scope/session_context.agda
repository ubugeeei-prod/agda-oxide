{-# OPTIONS --safe --without-K #-}

module session_context where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Matching the indices lets a relation on a single fibre consume both
-- second projections. It does not identify the projections themselves.
module RefinedPair {I : Set} {A : I → Set}
                   (R : {i j : I} → A i → A j → Set)
                   (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  open import Agda.Builtin.Sigma using (Σ; fst; snd)

  preserve : {x y : Σ I A} → fst x ≡ fst y → R (snd x) (snd y) → R (snd x) (snd y)
  preserve refl p = g p
