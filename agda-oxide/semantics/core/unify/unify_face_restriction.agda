{-# OPTIONS --safe --without-K #-}

module unify_face_restriction where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A value mentions interval variables, and applies heads and closures to
-- further values. A closure's body is a function of its environment.
data Value : Set where
  var : Nat → Value
  end : Bool → Value
  node : (Bool → Bool → Bool) → Value → Value → Value

same : Nat → Nat → Bool
same zero zero = true
same (suc x) (suc y) = same x y
same _ _ = false

choose : {A : Set} → Bool → A → A → A
choose true x _ = x
choose false _ y = y

-- Replace one variable by an endpoint without opening any body.
restrict : Nat → Bool → Value → Value
restrict i point (var j) = choose (same i j) (end point) (var j)
restrict i point (end b) = end b
restrict i point (node f x y) =
  node f (restrict i point x) (restrict i point y)

module _ (ρ : Nat → Bool) where
  read : (Nat → Bool) → Value → Bool
  read σ (var j) = σ j
  read σ (end b) = b
  read σ (node f x y) = f (read σ x) (read σ y)

  at : Nat → Bool → Nat → Bool
  at i point j = choose (same i j) point (ρ j)

  -- Reading the restriction is reading the value at the endpoint, which the
  -- ordinary path does by quoting it and evaluating it again.
  sound : ∀ i point v → read ρ (restrict i point v) ≡ read (at i point) v
  sound i point (var j) with same i j
  ... | true = refl
  ... | false = refl
  sound i point (end b) = refl
  sound i point (node f x y)
    rewrite sound i point x | sound i point y = refl

-- A value without the variable is returned as it stands.
data Without (i : Nat) : Value → Set where
  var : ∀ {j} → same i j ≡ false → Without i (var j)
  end : ∀ {b} → Without i (end b)
  node : ∀ {f x y} → Without i x → Without i y → Without i (node f x y)

unchanged : ∀ {i v} point → Without i v → restrict i point v ≡ v
unchanged point (var p) rewrite p = refl
unchanged point end = refl
unchanged point (node p q)
  rewrite unchanged point p | unchanged point q = refl
