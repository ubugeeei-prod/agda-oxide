{-# OPTIONS --safe --without-K #-}

module expression_subject where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- Model the survivors after overlap resolution. A provisional lookup
-- supplies a class index, while the full lookup supplies its evidence.
module Subject (Index : Set) (Evidence : Index → Set) where
  record Candidate : Set where
    constructor candidate
    field
      index : Index
      witness : Evidence index

  infer : List Candidate → Maybe Index
  infer (candidate i _ ∷ []) = just i
  infer _ = nothing

  -- The full collection at the inferred index includes fields that
  -- could not be inspected while the local type was flexible.
  finish : (i : Index) → List (Evidence i) → Maybe (Evidence i)
  finish i (w ∷ []) = just w
  finish i _ = nothing

  unique : ∀ {i w} (xs : List (Evidence i)) → finish i xs ≡ just w → xs ≡ (w ∷ [])
  unique [] ()
  unique (x ∷ []) refl = refl
  unique (x ∷ y ∷ xs) ()

  new-field : ∀ {i} (global local : Evidence i) →
    infer (candidate i global ∷ []) ≡ just i →
    finish i (global ∷ local ∷ []) ≡ nothing
  new-field global local _ = refl
