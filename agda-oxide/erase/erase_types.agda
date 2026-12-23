{-# OPTIONS --safe --without-K #-}

module erase_types where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import erase_ir using (Mask)

data Type : Set where
  known unknown : Type

-- [export_type] walks a telescope and its mask together. Arguments beyond
-- the telescope, as behind a type alias, are kept and unknown.
parameters : Mask → List Type → List Type
parameters [] _ = []
parameters (true ∷ mask) [] = parameters mask []
parameters (false ∷ mask) [] = unknown ∷ parameters mask []
parameters (true ∷ mask) (_ ∷ types) = parameters mask types
parameters (false ∷ mask) (type ∷ types) = type ∷ parameters mask types

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

retained-count : Mask → Nat
retained-count [] = zero
retained-count (true ∷ mask) = retained-count mask
retained-count (false ∷ mask) = suc (retained-count mask)

-- The declaration has one parameter for each argument that a call passes,
-- however much of the telescope is visible.
agree : ∀ mask types → length (parameters mask types) ≡ retained-count mask
agree [] _ = refl
agree (true ∷ mask) [] = agree mask []
agree (false ∷ mask) [] rewrite agree mask [] = refl
agree (true ∷ mask) (_ ∷ types) = agree mask types
agree (false ∷ mask) (_ ∷ types) rewrite agree mask types = refl
