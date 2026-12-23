{-# OPTIONS --safe --without-K #-}

module hole_runs where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- After a run, every name that it declared must have a definition.
module Generated (Name : Set) (defined : Name → Bool) where

  check : List Name → Bool
  check [] = true
  check (x ∷ xs) with defined x
  ... | true = check xs
  ... | false = false

  data _∈_ (x : Name) : List Name → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  -- An accepted run leaves no declared name without its definition.
  sound : ∀ xs → check xs ≡ true → ∀ {x} → x ∈ xs → defined x ≡ true
  sound (y ∷ xs) accepted member with defined y in eq
  sound (y ∷ xs) accepted here | true = eq
  sound (y ∷ xs) accepted (there member) | true = sound xs accepted member
  sound (y ∷ xs) () member | false

  complete : ∀ xs → (∀ {x} → x ∈ xs → defined x ≡ true) → check xs ≡ true
  complete [] all = refl
  complete (x ∷ xs) all with defined x | all here
  ... | true | refl = complete xs (λ member → all (there member))
