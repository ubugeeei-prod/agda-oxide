{-# OPTIONS --safe --without-K --erased-cubical #-}

module unify_intersection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive.Cubical using (I)

-- The shared arguments are fixed by the context. The replacement is
-- chosen before binding the last input, so it cannot depend on it.
module LastInput {A B : Set} (f : A → B) (replacement : A)
                 (agree : ∀ x → f x ≡ f replacement) where
  reduced : B
  reduced = f replacement

  preserves : ∀ x → f x ≡ reduced
  preserves x = agree x

  constant : ∀ x y → f x ≡ f y
  constant x y with f x | f y | agree x | agree y
  ... | .(f replacement) | .(f replacement) | refl | refl = refl

-- The line must agree with its restriction at every interval input.
-- Agreement between its two endpoints alone would not suffice.
module Coordinate {Γ B : Set} (line : Γ → I → B) (fixed : I)
                  (agree : ∀ γ i → line γ i ≡ line γ fixed) where
  restricted : Γ → B
  restricted γ = line γ fixed

  preserves : ∀ γ i → line γ i ≡ restricted γ
  preserves γ i = agree γ i
