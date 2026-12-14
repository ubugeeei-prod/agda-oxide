{-# OPTIONS --safe --without-K #-}

-- A value of one of two types. By convention `left` carries an error.
module prelude.either where

open import Agda.Primitive using (_⊔_)

data Either {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  left : A → Either A B
  right : B → Either A B

either : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →
  (A → C) → (B → C) → Either A B → C
either f g (left x) = f x
either f g (right y) = g y

map : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →
  (B → C) → Either A B → Either A C
map f (left x) = left x
map f (right y) = right (f y)

map-left : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →
  (A → C) → Either A B → Either C B
map-left f (left x) = left (f x)
map-left f (right y) = right y

infixl 1 _>>=_

_>>=_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →
  Either A B → (B → Either A C) → Either A C
left x >>= f = left x
right y >>= f = f y
