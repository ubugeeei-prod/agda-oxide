{-# OPTIONS --safe --without-K #-}

module cli_check where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Given several workers and at least two sources, every source must
-- be a file before a check can leave the calling domain.
data Source : Set where
  file standard-input : Source

data Route : Set where
  serial parallel : Route

route : List Source → Route
route [] = parallel
route (standard-input ∷ rest) = serial
route (file ∷ rest) = route rest

data Files : List Source → Set where
  none : Files []
  more : ∀ {rest} → Files rest → Files (file ∷ rest)

only-files : ∀ sources → route sources ≡ parallel → Files sources
only-files [] p = none
only-files (file ∷ rest) p = more (only-files rest p)
