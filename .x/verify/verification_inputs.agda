{-# OPTIONS --safe --without-K #-}

module verification_inputs where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Each implementation in the proof inventory needs a specification,
-- a corresponding test and a safe declaration in the specification.
data Entry : Set where
  checked : Bool → Bool → Bool → Entry

ready : List Entry → Bool
ready [] = true
ready (checked true true true ∷ rest) = ready rest
ready (checked true true false ∷ rest) = false
ready (checked true false safe ∷ rest) = false
ready (checked false tested safe ∷ rest) = false

data Complete : List Entry → Set where
  empty : Complete []
  more : ∀ {rest} → Complete rest → Complete (checked true true true ∷ rest)

all-inputs-checked : ∀ entries → ready entries ≡ true → Complete entries
all-inputs-checked [] p = empty
all-inputs-checked (checked true true true ∷ rest) p =
  more (all-inputs-checked rest p)
