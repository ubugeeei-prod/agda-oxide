{-# OPTIONS --safe --without-K #-}

module hole_scopes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

-- Extensions of one context by domains over the variables before them, the
-- newest last.
data Extension (Origin : Set) : Set₁
Environment : ∀ {Origin} → Extension Origin → Set

data Extension Origin where
  origin : Extension Origin
  _▷_ : (scope : Extension Origin) → (Environment scope → Set) →
    Extension Origin

Environment {Origin} origin = Origin
Environment (scope ▷ domain) = Σ (Environment scope) domain

-- Two extensions are equivalent if their domains agree at the variables that
-- were already matched.
data Equivalent {Origin : Set} : Extension Origin → Extension Origin → Set₁
move : ∀ {Origin} {left right : Extension Origin} →
  Equivalent left right → Environment left → Environment right

data Equivalent where
  origin : Equivalent origin origin
  extend : ∀ {left right} {A : Environment left → Set}
    {B : Environment right → Set} (same : Equivalent left right) →
    (∀ values → A values → B (move same values)) →
    Equivalent (left ▷ A) (right ▷ B)

move origin values = values
move (extend same convert) (values , value) =
  move same values , convert values value

-- So a term made in one can be used in the other, and the original context's
-- own variables do not move.
use : ∀ {Origin} {left right : Extension Origin} {T : Set} →
  Equivalent left right → (Environment right → T) → Environment left → T
use same term values = term (move same values)

unmoved : ∀ {Origin} (values : Origin) → move origin values ≡ values
unmoved values = refl
