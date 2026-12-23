{-# OPTIONS --safe --without-K #-}

module interval_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- At primHComp, complete_composition may update the definition of primComp
-- only when both its slot and primTransp have already been bound.
module Completion (Id : Set) (hcomp : Id) where
  data Update : Set where
    unchanged : Update
    install : (slot transport composition : Id) → Update

  complete : Maybe Id → Maybe Id → Update
  complete (just slot) (just transport) = install slot transport hcomp
  complete _ _ = unchanged

  missing-slot : ∀ transport → complete nothing transport ≡ unchanged
  missing-slot transport = refl

  missing-transport : ∀ slot → complete slot nothing ≡ unchanged
  missing-transport nothing = refl
  missing-transport (just slot) = refl

  composition-uses-hcomp : ∀ slot transport i t c →
    complete slot transport ≡ install i t c → c ≡ hcomp
  composition-uses-hcomp nothing _ _ _ _ ()
  composition-uses-hcomp (just _) nothing _ _ _ ()
  composition-uses-hcomp (just _) (just _) _ _ _ refl = refl
