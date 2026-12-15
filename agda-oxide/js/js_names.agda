{-# OPTIONS --safe --without-K #-}

module js_names where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- Slot zero is the base spelling. Subsequent slots append a decimal
-- suffix. A true entry marks an occupied spelling in the finite table.
first-free : List Bool → ℕ
first-free [] = zero
first-free (false ∷ _) = zero
first-free (true ∷ rest) = suc (first-free rest)

occupied : List Bool → ℕ → Bool
occupied [] _ = false
occupied (used ∷ _) zero = used
occupied (_ ∷ rest) (suc n) = occupied rest n

fresh : ∀ used → occupied used (first-free used) ≡ false
fresh [] = refl
fresh (false ∷ _) = refl
fresh (true ∷ rest) = fresh rest

skip-used : first-free (true ∷ true ∷ false ∷ true ∷ []) ≡ 2
skip-used = refl
