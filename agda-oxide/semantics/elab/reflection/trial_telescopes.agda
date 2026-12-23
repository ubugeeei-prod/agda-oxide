{-# OPTIONS --safe --without-K #-}

module trial_telescopes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {Binder Domain : Set} where

  -- A type with its domains, and the shape that stays after they are hidden.
  data Type : Set where
    pi : Binder → Domain → Type → Type
    result : Domain → Type

  data Shape : Set where
    pi : Binder → Shape → Shape
    result : Shape

  shape : Type → Shape
  shape (pi binder _ body) = pi binder (shape body)
  shape (result _) = result

  binders : Type → List Binder
  binders (pi binder _ body) = binder ∷ binders body
  binders (result _) = []

  shown : Shape → List Binder
  shown (pi binder body) = binder ∷ shown body
  shown result = []

  -- The shape has every binder of the type in order.
  complete : ∀ type → shown (shape type) ≡ binders type
  complete (pi binder _ body) rewrite complete body = refl
  complete (result _) = refl

  replace : (Domain → Domain) → Type → Type
  replace f (pi binder domain body) = pi binder (f domain) (replace f body)
  replace f (result domain) = result (f domain)

  -- It says nothing about the domains.
  independent : ∀ f type → shape (replace f type) ≡ shape type
  independent f (pi binder _ body) rewrite independent f body = refl
  independent f (result _) = refl
