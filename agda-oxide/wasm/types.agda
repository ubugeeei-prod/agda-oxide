{-# OPTIONS --safe --without-K #-}

module types where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- The recursion group in the order that [fixed_type_section] writes it.
data Fixed : Set where
  fields data-type nat closure float word table limbs big : Fixed

group : List Fixed
group = fields ∷ data-type ∷ nat ∷ closure ∷ float ∷ word ∷ table ∷ limbs ∷ big ∷ []

-- The index constants, counted from the units type at 0.
index : Fixed → Nat
index fields = 1
index data-type = 2
index nat = 3
index closure = 4
index float = 5
index word = 6
index table = 7
index limbs = 8
index big = 9

numbered : Nat → List Fixed → List Nat
numbered _ [] = []
numbered n (_ ∷ rest) = n ∷ numbered (suc n) rest

indices : List Fixed → List Nat
indices [] = []
indices (t ∷ rest) = index t ∷ indices rest

-- Every constant names the position of its type in the section.
agree : indices group ≡ numbered 1 group
agree = refl
