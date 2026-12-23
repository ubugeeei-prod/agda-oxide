{-# OPTIONS --cubical --safe #-}

module goal_boundary where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; i1; primINeg)

-- A goal under a path lambda has to agree with the endpoints of the path.
-- The goal in [sym p i] has the faces [i = i0 ⊢ y] and [i = i1 ⊢ x].
module _ {A : Set} {x y : A} where

  sym : x ≡ y → y ≡ x
  sym p i = p (primINeg i)

  left-face : (p : x ≡ y) → sym p i0 ≡ y
  left-face p _ = y

  right-face : (p : x ≡ y) → sym p i1 ≡ x
  right-face p _ = x
