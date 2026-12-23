{-# OPTIONS --safe --without-K #-}

module goal_instances where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- How a candidate compares with the goal in a trial.
data Trial : Set where
  fits different waits : Trial

module _ {Name : Set} (try : Name → Trial) where

  data Matches : Set where
    refused : Matches
    found : List Name → Matches

  matching : List Name → Matches
  matching [] = found []
  matching (name ∷ names) with try name | matching names
  ... | waits | _ = refused
  ... | _ | refused = refused
  ... | fits | found matches = found (name ∷ matches)
  ... | different | found matches = found matches

  data All (P : Name → Set) : List Name → Set where
    [] : All P []
    _∷_ : ∀ {name names} → P name → All P names → All P (name ∷ names)

  -- An answer lists only candidates that fit, and exists only if no
  -- candidate had to wait.
  sound : ∀ names {matches} → matching names ≡ found matches →
    All (λ name → try name ≡ fits) matches
  sound [] refl = []
  sound (name ∷ names) answer with try name in trial | matching names in rest
  sound (name ∷ names) () | waits | _
  sound (name ∷ names) () | fits | refused
  sound (name ∷ names) () | different | refused
  sound (name ∷ names) refl | fits | found _ = trial ∷ sound names rest
  sound (name ∷ names) refl | different | found _ = sound names rest
