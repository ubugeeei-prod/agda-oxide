{-# OPTIONS --safe --without-K #-}

module generate_input_table where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the generator's final filter: a key whose merged candidates
-- are empty is dropped, as Agda's agda-input-nonempty drops it, and every
-- other key is kept in order. generate_input_table_test.ml checks the
-- executable on a small input; this model does not prove it.

record Entry (Key Text : Set) : Set where
  constructor entry
  field
    key : Key
    candidates : List Text

module Filter {Key Text : Set} where

  nonempty : List (Entry Key Text) → List (Entry Key Text)
  nonempty [] = []
  nonempty (entry k [] ∷ rest) = nonempty rest
  nonempty (entry k (c ∷ cs) ∷ rest) = entry k (c ∷ cs) ∷ nonempty rest

  data All-nonempty : List (Entry Key Text) → Set where
    done : All-nonempty []
    keep : ∀ k c cs rest → All-nonempty rest →
           All-nonempty (entry k (c ∷ cs) ∷ rest)

  -- Every printed key has a default translation.
  filtered : ∀ entries → All-nonempty (nonempty entries)
  filtered [] = done
  filtered (entry k [] ∷ rest) = filtered rest
  filtered (entry k (c ∷ cs) ∷ rest) = keep k c cs (nonempty rest) (filtered rest)
