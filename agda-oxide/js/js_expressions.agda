{-# OPTIONS --safe --without-K #-}

module js_expressions where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _==_)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Two characters are compared by code point, without making naturals of
-- them. The checker's conversion is injective, so the answer is the same.
record Char : Set where
  constructor code
  field
    point : Nat

open Char using (point)

compared : Char → Char → Bool
compared x y = point x == point y

injective : ∀ x y → point x ≡ point y → x ≡ y
injective (code _) (code _) same = cong code same
