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

  -- Later domains may mention the coordinate. The reduced family
  -- depends only on the prefix, so it remains valid beneath them.
  under : (X : Γ → I → Set) → ∀ γ i → X γ i → line γ i ≡ restricted γ
  under X γ i _ = preserves γ i

-- The last input supplies a replacement for the preceding one.
-- The prefix and the final input remain available to the solution.
module Diagonal {Γ A : Set} {B : Γ → A → Set}
                (f : (γ : Γ) → A → (y : A) → B γ y)
                (agree : ∀ γ x y → f γ x y ≡ f γ y y) where
  restricted : (γ : Γ) → (y : A) → B γ y
  restricted γ y = f γ y y

  preserves : ∀ γ x y → f γ x y ≡ restricted γ y
  preserves γ x y = agree γ x y
