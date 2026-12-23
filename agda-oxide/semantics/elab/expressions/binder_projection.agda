{-# OPTIONS --safe --without-K #-}

module binder_projection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A family packages its index type with a dependent predicate. The
-- lambda pattern introduces a local name at the applied index type.
Family : Set₁
Family = Σ Set (λ I → I → Set)

Index : Family → Set
Index F = fst F

Point : Family → Set
Point F = Σ (Index F) (snd F)

index : (F : Family) → Point F → Index F
index F = λ (i , _) → i

evidence : (F : Family) (p : Point F) → snd F (index F p)
evidence F = λ (i , proof) → proof

-- Opening the family after projection gives the same index and proof
-- as opening it before the pattern is checked.
module Opened (I : Set) (P : I → Set) (p : Σ I P) where
  same-index : index (I , P) p ≡ fst p
  same-index = refl

  same-evidence : evidence (I , P) p ≡ snd p
  same-evidence = refl
