{-# OPTIONS --safe --without-K #-}

module erase_relevance where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A type is erasable when any two of its values are equal: a value then
-- carries no information.
Proof : Set → Set
Proof A = (x y : A) → x ≡ y

data None : Set where

data Only (A B : Set) : Set where
  only : A → B → Only A B

-- A datatype without constructors is erasable.
none : Proof None
none ()

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

-- So is one with a single constructor whose fields are all erasable.
single : ∀ {A B} → Proof A → Proof B → Proof (Only A B)
single first second (only a b) (only c d) = cong₂ only (first a c) (second b d)

data Two : Set where
  left right : Two

-- Two constructors tell values apart, whatever their fields.
apart : Proof Two → None
apart same with same left right
... | ()
