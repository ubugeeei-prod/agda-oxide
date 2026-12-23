{-# OPTIONS --safe --without-K #-}

module tc_run where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- The stand-ins of a run are numbered in order, so a checkpoint keeps only
-- their count. Dropping the later ones gives back the earlier table.
module _ {Entry : Set} where

  _++_ : List Entry → List Entry → List Entry
  [] ++ added = added
  (x ∷ saved) ++ added = x ∷ (saved ++ added)

  length : List Entry → ℕ
  length [] = zero
  length (_ ∷ saved) = suc (length saved)

  truncate : ℕ → List Entry → List Entry
  truncate zero table = []
  truncate (suc count) [] = []
  truncate (suc count) (x ∷ table) = x ∷ truncate count table

  restored : ∀ saved added → truncate (length saved) (saved ++ added) ≡ saved
  restored [] added = refl
  restored (x ∷ saved) added rewrite restored saved added = refl
