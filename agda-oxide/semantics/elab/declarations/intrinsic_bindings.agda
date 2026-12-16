{-# OPTIONS --safe --without-K #-}

module intrinsic_bindings where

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

-- The endpoint check compares the entire fiber at the empty face.
-- The specification abstracts over the representation of contractions.
module EmptyFace (A B : Set) (f : A → B) where
  record Fiber (y : B) : Set where
    field
      point : A
      path : f point ≡ y

  module Transport
    (Witness : B → Set)
    (center : ∀ y → Witness y → Fiber y)
    (extend-empty : ∀ y → Witness y → Fiber y)
    (computes : ∀ y w → extend-empty y w ≡ center y w) where

    selected : ∀ y → Witness y → A
    selected y w = Fiber.point (center y w)

    image : ∀ y w → f (selected y w) ≡ y
    image y w = Fiber.path (center y w)

    endpoint : ∀ y w → Fiber.point (extend-empty y w) ≡ selected y w
    endpoint y w rewrite computes y w = refl
