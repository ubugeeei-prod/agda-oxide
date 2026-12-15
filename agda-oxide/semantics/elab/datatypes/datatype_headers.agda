{-# OPTIONS --safe --without-K #-}

module datatype_headers where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import datatypes using (_≤ᵇ_; _∧_; maximum; maximum-fits; all-fit)

-- For closed finite levels, the size exception in index_sorts leaves the
-- comparison for every ordinary index intact, including those after a size.
data Index : Set where
  size : Index
  ordinary : ℕ → Index

levels : List Index → List ℕ
levels [] = []
levels (size ∷ rest) = levels rest
levels (ordinary n ∷ rest) = n ∷ levels rest

fits : List Index → ℕ → Bool
fits [] d = true
fits (size ∷ rest) d = fits rest d
fits (ordinary n ∷ rest) d = (n ≤ᵇ d) ∧ fits rest d

ordinary-fit : ∀ xs d → all-fit (levels xs) d ≡ fits xs d
ordinary-fit [] d = refl
ordinary-fit (size ∷ rest) d = ordinary-fit rest d
ordinary-fit (ordinary n ∷ rest) d rewrite ordinary-fit rest d = refl

indices-fit : ∀ xs d → (maximum (levels xs) ≤ᵇ d) ≡ fits xs d
indices-fit xs d rewrite maximum-fits (levels xs) d = ordinary-fit xs d

large-after-size : fits (size ∷ ordinary 2 ∷ []) 1 ≡ false
large-after-size = refl
