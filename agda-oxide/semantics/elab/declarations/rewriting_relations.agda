{-# OPTIONS --safe --without-K #-}

module rewriting_relations where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A type is a telescope of visible or hidden binders above a codomain, which
-- is a sort or not.

record Type : Set where
  constructor telescope
  field
    binders : List Bool
    is-sort : Bool

-- A rewrite relation takes two visible arguments last, and is a family.
data Relates : List Bool → Set where
  sides : Relates (true ∷ true ∷ [])
  parameter : ∀ {visible binders} → Relates binders → Relates (visible ∷ binders)

data Relation : Type → Set where
  relation : ∀ {binders} → Relates binders → Relation (telescope binders true)

-- The checker looks at the binders from the last one, as a context keeps them.
last-two-visible : List Bool → Bool
last-two-visible (true ∷ true ∷ _) = true
last-two-visible _ = false

_onto_ : List Bool → List Bool → List Bool
[] onto newer = newer
(binder ∷ binders) onto newer = binders onto (binder ∷ newer)

-- Every relation passes, whatever its parameters.
passes : ∀ {binders} → Relates binders → ∀ older →
  last-two-visible (binders onto older) ≡ true
passes sides older = refl
passes (parameter {visible} relates) older = passes relates (visible ∷ older)

-- With two visible sides, any earlier parameters are admitted.
extend : ∀ {is-sort} visible {binders} →
  Relation (telescope binders is-sort) →
  Relation (telescope (visible ∷ binders) is-sort)
extend visible (relation relates) = relation (parameter relates)

-- One binder is too few, a hidden side is refused, and so is a type that is
-- not a family.
one-binder : ∀ {A : Set} {visible} → Relates (visible ∷ []) → A
one-binder (parameter ())

no-hidden-side : ∀ {A : Set} → Relates (true ∷ false ∷ []) → A
no-hidden-side (parameter (parameter ()))

no-element : ∀ {A : Set} {binders} → Relation (telescope binders false) → A
no-element ()

-- Aliases, projections, and scoping are covered by the executable cases.
