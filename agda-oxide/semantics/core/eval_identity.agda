{-# OPTIONS --safe --without-K #-}

module eval_identity where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)
open import eval_faces using (module FaceSystems)

-- Agda's trX clause for a cast has an inner move in the starting
-- fiber, an identity branch at refl and an outer move along the
-- corrected index. A direct field with identity transport can
-- discard both moves independently of the corrected line.
module IdentityCastProjection {a r b : Level}
  (A : Set a) (R : A → Set r) (B : Set b)
  (project : ∀ x → R x → B)
  (move : (q : FaceSystems.Position → A) →
    R (q FaceSystems.at0) → R (q FaceSystems.at1))
  (moveField : B → B)
  (direct : ∀ q u → project (q FaceSystems.at1) (move q u) ≡
    moveField (project (q FaceSystems.at0) u)) where
  open FaceSystems using (Position; at0; at1)

  cast : (q : Position → A) → R (q at0) → R (q at1)
  cast q u = move q (move (λ _ → q at0) u)

  twice : ∀ q u → project (q at1) (cast q u) ≡
    moveField (moveField (project (q at0) u))
  twice q u
    rewrite direct q (move (λ _ → q at0) u)
          | direct (λ _ → q at0) u = refl

  fixed : (∀ x → moveField x ≡ x) →
    ∀ q u → project (q at1) (cast q u) ≡ project (q at0) u
  fixed ident q u
    rewrite twice q u
          | ident (moveField (project (q at0) u))
          | ident (project (q at0) u) = refl
