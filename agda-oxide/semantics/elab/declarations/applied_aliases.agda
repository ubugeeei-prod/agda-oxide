{-# OPTIONS --safe --without-K #-}

module applied_aliases where

open import Agda.Builtin.Equality using (_≡_; refl)

-- An alias abstracts its own context before the original record
-- parameters. Supplying the context leaves the projection polymorphic.
module Origin (A : Set) where
  record Box (x : A) : Set where
    field value : A

module Alias (T : Set) where
  module Get = Origin.Box

module Applied (T : Set) where
  module Copy = Alias T

  projection : ∀ {A : Set} {x : A} (b : Origin.Box A x) →
    Copy.Get.value b ≡ Origin.Box.value b
  projection b = refl
