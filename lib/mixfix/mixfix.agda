{-# OPTIONS --safe --without-K #-}

module mixfix where

open import Agda.Builtin.Equality using (_≡_; refl)
open import joined using (List; []; _∷_)

------------------------------------------------------------------------
-- Output arguments retain source order when built from the right.

data ArgumentRange (A : Set) : Set where
  empty : ArgumentRange A
  _▻_ : ArgumentRange A → A → ArgumentRange A

append-one : ∀ {A} → List A → A → List A
append-one [] x = x ∷ []
append-one (x ∷ xs) y = x ∷ append-one xs y

infixr 5 _++_
_++_ : ∀ {A} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

in-source-order : ∀ {A} → ArgumentRange A → List A
in-source-order empty = []
in-source-order (earlier ▻ last) = append-one (in-source-order earlier) last

from-right : ∀ {A} → ArgumentRange A → List A → List A
from-right empty suffix = suffix
from-right (earlier ▻ last) suffix = from-right earlier (last ∷ suffix)

append-one-++ : ∀ {A} (xs : List A) x suffix →
  xs ++ (x ∷ suffix) ≡ append-one xs x ++ suffix
append-one-++ [] x suffix = refl
append-one-++ (y ∷ ys) x suffix rewrite append-one-++ ys x suffix = refl

from-right-order : ∀ {A} (range : ArgumentRange A) suffix →
  from-right range suffix ≡ in-source-order range ++ suffix
from-right-order empty suffix = refl
from-right-order (earlier ▻ last) suffix
  rewrite from-right-order earlier (last ∷ suffix) =
  append-one-++ (in-source-order earlier) last suffix
