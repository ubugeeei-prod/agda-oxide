{-# OPTIONS --safe --without-K #-}

module unify_intersection where

open import Agda.Builtin.Equality using (_≡_; refl)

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
