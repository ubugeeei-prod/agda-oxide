{-# OPTIONS --safe --without-K #-}

module tag_projection where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)

module _ {Witness : Bool → Set} {Result : Set} where
  -- The clauses [true , _] and [false , _] of a with-function,
  on-pair : Result → Result → Σ Bool Witness → Result
  on-pair yes no (true , _) = yes
  on-pair yes no (false , _) = no

  -- and the same clauses on the tag alone.
  on-tag : Result → Result → Bool → Result
  on-tag yes no true = yes
  on-tag yes no false = no

  -- Clauses that ignore the witness only need the projected tag.
  project-tag : ∀ yes no pair → on-pair yes no pair ≡ on-tag yes no (fst pair)
  project-tag yes no (true , _) = refl
  project-tag yes no (false , _) = refl
