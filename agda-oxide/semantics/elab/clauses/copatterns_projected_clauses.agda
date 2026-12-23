{-# OPTIONS --safe --without-K #-}

module copatterns_projected_clauses where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- A clause head: a function given patterns, under projections that are given
-- patterns in turn.
data Head (Name Field Pattern : Set) : Set where
  name : Name → List Pattern → Head Name Field Pattern
  field-of : Head Name Field Pattern → Field → List Pattern →
    Head Name Field Pattern

module _ {Name Field Pattern : Set} where

  -- What a head eliminates its function with, projections included.
  data Step : Set where
    apply : Pattern → Step
    project : Field → Step

  applied : List Pattern → List Step
  applied [] = []
  applied (p ∷ ps) = apply p ∷ applied ps

  applied-++ : ∀ ps qs → applied (ps ++ qs) ≡ applied ps ++ applied qs
  applied-++ [] qs = refl
  applied-++ (p ∷ ps) qs rewrite applied-++ ps qs = refl

  ++-assoc : ∀ (xs ys zs : List Step) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc [] ys zs = refl
  ++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

  steps : Head Name Field Pattern → List Step
  steps (name _ ps) = applied ps
  steps (field-of h f ps) = steps h ++ (project f ∷ applied ps)

  -- Taking the innermost projection off joins the patterns on its two sides.
  -- The projections around it stay in place.
  data Peel : (from : Head Name Field Pattern) (before : List Pattern)
      (f : Field) (rest : List Step) (to : List Step) → Set where
    innermost : ∀ {g before f after} →
      Peel (field-of (name g before) f after) before f
        (applied after) (applied (before ++ after))
    around : ∀ {h before f rest to g ps} → Peel h before f rest to →
      Peel (field-of h g ps) before f
        (rest ++ (project g ∷ applied ps)) (to ++ (project g ∷ applied ps))

  -- The clause that remains has the same eliminations, without that one.
  keeps-order : ∀ {h before f rest to} → Peel h before f rest to →
    to ≡ applied before ++ rest
  keeps-order (innermost {before = before} {after = after}) =
    applied-++ before after
  keeps-order (around {before = before} {rest = rest} {g = g} {ps = ps} inner)
    rewrite keeps-order inner =
      ++-assoc (applied before) rest (project g ∷ applied ps)

  removes-one : ∀ {h before f rest to} → Peel h before f rest to →
    steps h ≡ applied before ++ (project f ∷ rest)
  removes-one innermost = refl
  removes-one
    (around {before = before} {f = f} {rest = rest} {g = g} {ps = ps} inner)
    rewrite removes-one inner =
      ++-assoc (applied before) (project f ∷ rest) (project g ∷ applied ps)
