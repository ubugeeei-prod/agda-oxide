{-# OPTIONS --safe --without-K #-}

module termination_shape where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import termination_compare using (_<_; <-base; <-step; Acc; acc; <-wf)

-- Decision 0746. An equation forced by an index can expose a point of
-- a higher inductive type. A path identifying that point and its field
-- rules out strict descent for any natural-valued measure.
module ForcedShape where
  open import Agda.Builtin.Maybe using (Maybe; nothing; just)

  data Impossible : Set where

  no-cycle : ∀ n → Acc n → n < n → Impossible
  no-cycle n (acc below) p = no-cycle n (below n p) p

  path-blocks : ∀ {A : Set} (size : A → ℕ) (point : A → A) (x : A) →
    point x ≡ x → size x < size (point x) → Impossible
  path-blocks size point x eq p rewrite eq = no-cycle (size x) (<-wf (size x)) p

  -- Model a single route through the fields of a forced shape.
  -- Ordinary constructors increase the measure by one. The measure
  -- at a higher point may be arbitrary, including the field's own.
  data Shape : Set where
    leaf : ℕ → Shape
    ordinary higher : Shape → Shape

  measure : (ℕ → ℕ) → Shape → ℕ
  measure h (leaf n) = n
  measure h (ordinary t) = suc (measure h t)
  measure h (higher t) = h (measure h t)

  -- A route may end at the opaque point, but cannot cross it.
  follow : ℕ → Shape → Maybe Shape
  follow zero t = just t
  follow (suc n) (leaf _) = nothing
  follow (suc n) (ordinary t) = follow n t
  follow (suc n) (higher _) = nothing

  sound : ∀ h n t u → follow (suc n) t ≡ just u → measure h u < measure h t
  sound h n (leaf _) u ()
  sound h zero (ordinary t) .t refl = <-base
  sound h (suc n) (ordinary t) u p = <-step (sound h n t u p)
  sound h n (higher _) u ()

  -- All outer ordinary steps survive, regardless of what is inside.
  surround : ℕ → Shape → Shape
  surround zero t = t
  surround (suc n) t = ordinary (surround n t)

  exposed : ∀ n t → follow n (surround n t) ≡ just t
  exposed zero t = refl
  exposed (suc n) t = exposed n t

  protected : ∀ n t → follow (suc n) (surround n (higher t)) ≡ nothing
  protected zero t = refl
  protected (suc n) t = protected n t

  outer-descent : ∀ h n t →
    measure h (higher t) < measure h (surround (suc n) (higher t))
  outer-descent h n t =
    sound h n (surround (suc n) (higher t)) (higher t) (exposed (suc n) (higher t))

  -- Even a single forced higher step would invalidate soundness.
  no-universal-step : (∀ h t → measure h t < measure h (higher t)) → Impossible
  no-universal-step step = no-cycle zero (<-wf zero) (step (λ n → n) (leaf zero))

-- Model the two endpoint equations propositionally. Evaluating the
-- selected coordinate preserves the field's depth. The node supplies
-- the only strict step.
module PathField (I : Set) (i0 i1 : I) where
  data Tree : Set where
    leaf : Tree
    node : (f g : ℕ → Tree) (p : I → Tree) →
           p i0 ≡ f zero → p i1 ≡ g zero → Tree

  depth : Tree → I → ℕ
  depth leaf i = zero
  depth (node f g p _ _) i = suc (depth (p i) i)

  descends : ∀ f g p left right i →
    depth (p i) i < depth (node f g p left right) i
  descends f g p left right i = <-base

-- Selecting a branch via an applied variable and an inductive projection
-- preserves the strict step supplied by the enclosing node.
module ProjectedBranch where
  open import Agda.Builtin.Sigma using (Σ; snd)

  data Tree : Set where
    leaf : Tree
    node : (ℕ → Σ ℕ (λ _ → ℕ → Tree)) → Tree

  depth : Tree → ℕ → ℕ → ℕ
  depth leaf i j = zero
  depth (node f) i j = suc (depth (snd (f i) j) i j)

  descends : ∀ f i j → depth (snd (f i) j) i j < depth (node f) i j
  descends f i j = <-base
