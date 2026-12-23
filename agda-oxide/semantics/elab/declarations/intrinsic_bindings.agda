{-# OPTIONS --safe --without-K #-}

module intrinsic_bindings where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)

-- The families are tried in order. One that does not know the name leaves
-- the choice to the rest, and the first that does decides the definition.
module Dispatch (Definition : Set) where

  first : List (Maybe Definition) → Maybe Definition
  first [] = nothing
  first (just found ∷ _) = just found
  first (nothing ∷ rest) = first rest

  unknown-skipped : ∀ rest → first (nothing ∷ rest) ≡ first rest
  unknown-skipped rest = refl

  first-decides : ∀ found rest → first (just found ∷ rest) ≡ just found
  first-decides found rest = refl

  data Offers (found : Definition) : List (Maybe Definition) → Set where
    here : ∀ {rest} → Offers found (just found ∷ rest)
    there : ∀ {offer rest} → Offers found rest → Offers found (offer ∷ rest)

  found-is-offered : ∀ offers found →
    first offers ≡ just found → Offers found offers
  found-is-offered [] _ ()
  found-is-offered (just _ ∷ _) _ refl = here
  found-is-offered (nothing ∷ rest) found eq =
    there (found-is-offered rest found eq)
