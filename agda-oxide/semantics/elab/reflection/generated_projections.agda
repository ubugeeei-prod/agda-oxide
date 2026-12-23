{-# OPTIONS --safe --without-K #-}

module generated_projections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {Name Field : Set} where

  -- The left-hand side of a clause below its projections.
  data Lhs : Set where
    name : Name → Lhs
    field-of : Lhs → Field → Lhs

  project : Lhs → List Field → Lhs
  project lhs [] = lhs
  project lhs (f ∷ fields) = project (field-of lhs f) fields

  projections : Lhs → List Field → List Field
  projections (name _) outer = outer
  projections (field-of lhs f) outer = projections lhs (f ∷ outer)

  -- The projections of the left-hand side are the written ones in order.
  in-order : ∀ lhs fields →
    projections (project lhs fields) [] ≡ projections lhs fields
  in-order lhs [] = refl
  in-order lhs (f ∷ fields) = in-order (field-of lhs f) fields
