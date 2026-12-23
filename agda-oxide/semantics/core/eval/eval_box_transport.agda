{-# OPTIONS --safe --without-K #-}

module eval_box_transport where

open import Agda.Builtin.Equality using (_≡_; refl)

----------------------------------------------------------------------
-- Transport over the walls and base of a composition.
--
-- A box has a wall on each point of its extent, and a base that agrees
-- with the walls where they start. Proves that mapping a function over
-- both gives a box of the same extent, and that where the function is the
-- identity, which is where the transport face holds, the box is unchanged.

module Boxes (Extent Coordinate : Set) (start : Coordinate) where

  record Box (A : Set) : Set where
    field
      wall : Coordinate → Extent → A
      base : A
      agree : ∀ o → wall start o ≡ base

  open Box using (wall; base; agree)

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  map : ∀ {A B} → (A → B) → Box A → Box B
  map f box = record
    { wall = λ j o → f (wall box j o)
    ; base = f (base box)
    ; agree = λ o → cong f (agree box o)
    }

  wall-fixed : ∀ {A} (f : A → A) → (∀ x → f x ≡ x) → ∀ box j o →
    wall (map f box) j o ≡ wall box j o
  wall-fixed f fixed box j o = fixed (wall box j o)

  base-fixed : ∀ {A} (f : A → A) → (∀ x → f x ≡ x) → ∀ box →
    base (map f box) ≡ base box
  base-fixed f fixed box = fixed (base box)
