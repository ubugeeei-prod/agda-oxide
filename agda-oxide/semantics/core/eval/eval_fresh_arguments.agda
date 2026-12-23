{-# OPTIONS --safe --without-K #-}

module eval_fresh_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

data ⊥ : Set where

----------------------------------------------------------------------
-- When a function on a fresh record argument cannot be a given term.
--
-- Under projections a fresh argument stays neutral. A constructor of
-- plain data anywhere at the end of a path of projections therefore
-- differs from it. Proves that finding such a constructor refutes the
-- equality, by projecting both sides along the path.

module Neutral (Tag : Set) where

  data Value : Set where
    fresh : Value
    projected : ℕ → Value → Value
    record-of : List Value → Value
    data-of : Tag → Value

  lookup : List Value → ℕ → Value → Value
  lookup [] n other = other
  lookup (v ∷ vs) zero other = v
  lookup (v ∷ vs) (suc n) other = lookup vs n other

  project : ℕ → Value → Value
  project n (record-of fields) = lookup fields n (projected n (record-of fields))
  project n v = projected n v

  data NeutralValue : Value → Set where
    fresh : NeutralValue fresh
    projected : ∀ n {v} → NeutralValue v → NeutralValue (projected n v)

  data At : ℕ → List Value → Value → Set where
    here : ∀ {v vs} → At zero (v ∷ vs) v
    there : ∀ {n v w vs} → At n vs v → At (suc n) (w ∷ vs) v

  data HasData : Value → Set where
    here : ∀ {tag} → HasData (data-of tag)
    field-of : ∀ {n v fields} → At n fields v → HasData v →
      HasData (record-of fields)

  -- A neutral value is neither a constructor of data nor a record.
  refute : ∀ {v} → HasData v → NeutralValue v → ⊥
  refute here ()
  refute (field-of at inner) ()

  selected : ∀ {n fields v} other → At n fields v →
    lookup fields n other ≡ v
  selected other here = refl
  selected other (there at) = selected other at

  -- So a fresh argument never equals a record that holds data.
  distinct : ∀ {v} → HasData v → fresh ≡ v → ⊥
  distinct found refl = refute found fresh
