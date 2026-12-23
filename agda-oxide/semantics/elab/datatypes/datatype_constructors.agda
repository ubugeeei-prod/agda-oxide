{-# OPTIONS --safe --without-K #-}

module datatype_constructors where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

all : ∀ {A : Set} → (A → Bool) → List A → Bool
all p [] = true
all p (x ∷ xs) = p x ∧ all p xs

-- [now] is the universe check with the levels known when a constructor is
-- checked, and [finally] the same check once the header is finished.
module Retry {Sort : Set} (now finally : Sort → Bool)
  (monotone : ∀ s → now s ≡ true → finally s ≡ true) where

  blocked : List Sort → List Sort
  blocked [] = []
  blocked (s ∷ rest) with now s
  ... | true = blocked rest
  ... | false = s ∷ blocked rest

  -- Solving a level keeps the sorts that already fit, so retrying only the
  -- blocked ones decides whether every constructor fits.
  retry-blocked : ∀ sorts → all finally (blocked sorts) ≡ all finally sorts
  retry-blocked [] = refl
  retry-blocked (s ∷ rest) with now s | monotone s
  ... | true | fits rewrite fits refl = retry-blocked rest
  ... | false | _ rewrite retry-blocked rest = refl
