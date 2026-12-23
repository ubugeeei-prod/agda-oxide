{-# OPTIONS --safe --without-K #-}

module eval_transported_paths where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

----------------------------------------------------------------------
-- The system that transports a path at an observed point j.
--
-- Its faces are φ, ~ j and j, over the vertices of j. The first keeps the
-- original base; the others follow the lines of the two endpoints. Proves
-- that the system has the transported endpoints, provided that the base
-- has the endpoints of the lines wherever φ holds.

module System {A : Set} (base : Bool → A) (x y : A) where

  walls : Bool → Bool → A
  walls true j = base j
  walls false false = x
  walls false true = y

  left : ∀ φ → (φ ≡ true → base false ≡ x) → walls φ false ≡ x
  left true agree = agree refl
  left false agree = refl

  right : ∀ φ → (φ ≡ true → base true ≡ y) → walls φ true ≡ y
  right true agree = agree refl
  right false agree = refl

  -- On the transport face the path does not move.
  fixed : ∀ j → walls true j ≡ base j
  fixed j = refl
