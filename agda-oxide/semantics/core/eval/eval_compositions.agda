{-# OPTIONS --safe --without-K #-}

module eval_compositions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)

----------------------------------------------------------------------
-- The record filler that eval_compositions.ml builds for the
-- second field of a pair, as in Agda 2.8.0's defineHCompForFields:
--
--   hfillR i = hcomp (φ ∨ ~ i) (λ j → [φ ↦ u (i ∧ j), ~ i ↦ u₀]) u₀
--
-- The model has interval endpoints, a Boolean face, and a composition
-- that only promises its total-face law: on a total face it is its wall
-- at i1. A wall is defined only where its face holds. Proves:
--
-- * `fill-zero`: at i0 the filler is the base, whether or not φ holds.
--   The second field is therefore transported from a type whose first
--   field is the base's first field.
-- * `fill-one`: at i1 on the face φ the filler is the composition's own
--   wall at i1, the value the first field takes there.
-- * `union-agrees`: where both faces of the union hold, at i0 on φ,
--   the wall u (i0 ∧ j) is the base for every j, so the union is well
--   defined.
--
-- A specification proof about the rule, not about the OCaml code.

data Point : Set where
  i0 i1 : Point

min : Point → Point → Point
min i0 _ = i0
min i1 j = j

neg : Point → Point
neg i0 = i1
neg i1 = i0

holds : Point → Bool
holds i0 = false
holds i1 = true

or : Bool → Bool → Bool
or true _ = true
or false b = b

data Empty : Set where

T : Bool → Set
T true = ⊤
T false = Empty

-- A wall over the face φ, defined only where φ holds.
Wall : Set → Bool → Set
Wall A φ = Point → T φ → A

module Filler
  {A : Set}
  (hcomp : (φ : Bool) → Wall A φ → A → A)
  (total : (u : Wall A true) (u₀ : A) → hcomp true u u₀ ≡ u i1 tt)
  where

  -- The union [φ ↦ u (i ∧ j), ~ i ↦ u₀] as a wall over φ ∨ ~ i.
  walls : (φ : Bool) → Wall A φ → A → (i : Point) → Wall A (or φ (holds (neg i)))
  walls true u u₀ i j o = u (min i j) tt
  walls false u u₀ i0 j o = u₀
  walls false u u₀ i1 j ()

  fill : (φ : Bool) → Wall A φ → A → Point → A
  fill φ u u₀ i = hcomp (or φ (holds (neg i))) (walls φ u u₀ i) u₀

  -- The base must agree with the wall at i0 where φ holds.
  Boundary : (φ : Bool) → Wall A φ → A → Set
  Boundary φ u u₀ = (o : T φ) → u i0 o ≡ u₀

  fill-zero : (φ : Bool) (u : Wall A φ) (u₀ : A) →
    Boundary φ u u₀ → fill φ u u₀ i0 ≡ u₀
  fill-zero true u u₀ boundary
    rewrite total (walls true u u₀ i0) u₀ = boundary tt
  fill-zero false u u₀ _ = total (walls false u u₀ i0) u₀

  fill-one : (u : Wall A true) (u₀ : A) → fill true u u₀ i1 ≡ u i1 tt
  fill-one u u₀ = total (walls true u u₀ i1) u₀

  union-agrees : (u : Wall A true) (u₀ : A) → Boundary true u u₀ →
    (j : Point) → walls true u u₀ i0 j tt ≡ u₀
  union-agrees u u₀ boundary j = boundary tt
