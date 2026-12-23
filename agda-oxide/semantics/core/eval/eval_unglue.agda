{-# OPTIONS --safe --without-K #-}

module eval_unglue where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model a glued type at one vertex of its face. Where the face holds an
-- element is one of the side. Elsewhere it is one of the base.
module GluedElement {T A : Set} (f : T → A) where
  data Glued : Bool → Set where
    side : T → Glued true
    base : A → Glued false

  unglue : {face : Bool} → Glued face → A
  unglue (side t) = f t
  unglue (base a) = a

  -- A constructor lists an element of the side and a base that agrees with
  -- its image. Reading the base is right on both parts of the face.
  glue : (face : Bool) (t : T) (a : A) → Glued face
  glue true t a = side t
  glue false t a = base a

  constructed : (face : Bool) (t : T) (a : A) → f t ≡ a →
                unglue (glue face t a) ≡ a
  constructed true t a agrees = agrees
  constructed false t a agrees = refl

  -- The base alone does not determine an element on the face, so the
  -- equivalence must be applied there before looking at the constructor.
  on-face : (t : T) (a : A) → unglue (glue true t a) ≡ f t
  on-face t a = refl
