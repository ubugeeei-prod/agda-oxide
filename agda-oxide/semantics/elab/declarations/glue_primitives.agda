{-# OPTIONS --safe --without-K #-}

module glue_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)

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
