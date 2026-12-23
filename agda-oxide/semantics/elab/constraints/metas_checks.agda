{-# OPTIONS --safe --without-K #-}

module metas_checks where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A retry can read a type, adopt record fields or check erasure. The
-- first two observations are impossible for a stable data constructor.
-- Its fields can still contain holes. Their store entries are checked
-- independently when the declaration closes.
module ConstructorRetries where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Head : Set where
    ordinary : Head
    other : Head

  data Task : Set where
    retry : Head → Bool → ℕ → Task
    erase : ℕ → Task

  -- An erasure check and an informative retry both visit their token.
  visits : List Task → List ℕ
  visits [] = []
  visits (retry ordinary _ _ ∷ ts) = visits ts
  visits (retry other false _ ∷ ts) = visits ts
  visits (retry other true i ∷ ts) = i ∷ visits ts
  visits (erase i ∷ ts) = i ∷ visits ts

  trim : List Task → List Task
  trim [] = []
  trim (retry ordinary _ _ ∷ ts) = trim ts
  trim (retry other b i ∷ ts) = retry other b i ∷ trim ts
  trim (erase i ∷ ts) = erase i ∷ trim ts

  prepend : ∀ i {xs ys : List ℕ} → xs ≡ ys → (i ∷ xs) ≡ (i ∷ ys)
  prepend i refl = refl

  same-visits : ∀ ts → visits (trim ts) ≡ visits ts
  same-visits [] = refl
  same-visits (retry ordinary _ _ ∷ ts) = same-visits ts
  same-visits (retry other false _ ∷ ts) = same-visits ts
  same-visits (retry other true i ∷ ts) = prepend i (same-visits ts)
  same-visits (erase i ∷ ts) = prepend i (same-visits ts)
