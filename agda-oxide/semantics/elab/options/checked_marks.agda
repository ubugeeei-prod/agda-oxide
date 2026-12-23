{-# OPTIONS --safe --without-K #-}

module checked_marks where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A record can hold one directive of each class. Marking only the first one
-- of a class leaves every further one unchecked, so that it still raises its
-- warning. The flag tells whether the class was seen.
marked : Bool → ℕ → List Bool
marked seen zero = []
marked true (suc n) = false ∷ marked true n
marked false (suc n) = true ∷ marked true n

unchecked : List Bool → ℕ
unchecked [] = 0
unchecked (true ∷ marks) = unchecked marks
unchecked (false ∷ marks) = suc (unchecked marks)

rest-unchecked : ∀ n → unchecked (marked true n) ≡ n
rest-unchecked zero = refl
rest-unchecked (suc n) rewrite rest-unchecked n = refl

one-directive : unchecked (marked false 1) ≡ 0
one-directive = refl

duplicates-remain : ∀ n → unchecked (marked false (suc n)) ≡ n
duplicates-remain n = rest-unchecked n

-- Which syntax the checker decides is covered by the executable cases.
