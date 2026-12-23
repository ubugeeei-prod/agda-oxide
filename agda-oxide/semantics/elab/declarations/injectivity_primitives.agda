{-# OPTIONS --safe --without-K #-}

module injectivity_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl eq = eq

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- The postulated statement holds for every conversion that has a left
-- inverse. The primitive supplies it for a checked conversion only.
module Conversion {Source Target : Set}
  (convert : Source → Target) (recover : Target → Source)
  (recovers : ∀ x → recover (convert x) ≡ x) where

  injective : ∀ x y → convert x ≡ convert y → x ≡ y
  injective x y eq =
    trans (sym (recovers x)) (trans (cong recover eq) (recovers y))
