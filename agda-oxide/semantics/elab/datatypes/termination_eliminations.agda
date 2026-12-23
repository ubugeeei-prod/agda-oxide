{-# OPTIONS --safe --without-K #-}

module termination_eliminations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A record of functions defined by copatterns: one function for each field,
-- over the parameters of the definition.
record Pack (B C : Set) : Set where
  constructor pack
  field
    apply : B → C
    other : B → C

open Pack using (apply; other)

module FieldFunction {A B C : Set} (apply-function other-function : A → B → C)
  where
  packed : A → Pack B C
  apply (packed a) = apply-function a
  other (packed a) = other-function a

  -- A projected call is the call of that field's function, with the arguments
  -- before the projection and those after it.
  projected-call : ∀ a b → apply (packed a) b ≡ apply-function a b
  projected-call a b = refl

  -- Reading the projection as a function applied to the record is the same
  -- elimination.
  projection-function : (Pack B C → B → C) → A → B → C
  projection-function project a = project (packed a)

  as-function : ∀ a b → projection-function apply a b ≡ apply-function a b
  as-function a b = refl

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Eliminating in two steps is eliminating by the joined list, which is how
-- the view of a receiver extends to the view of its projection.
module Join {Value Elimination : Set}
  (eliminate : Value → Elimination → Value) where
  eliminate-all : Value → List Elimination → Value
  eliminate-all v [] = v
  eliminate-all v (x ∷ xs) = eliminate-all (eliminate v x) xs

  joined : ∀ v xs ys →
    eliminate-all v (xs ++ ys) ≡ eliminate-all (eliminate-all v xs) ys
  joined v [] ys = refl
  joined v (x ∷ xs) ys = joined (eliminate v x) xs ys
