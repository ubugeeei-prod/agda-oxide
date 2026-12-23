{-# OPTIONS --safe --without-K #-}

module js_declarations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

data Type : Set where
  natural unknown : Type
  variable-of : Nat → Type
  function : Type → Type → Type

-- A constant export cannot be generic, so its variables become unknown.
ground : Type → Type
ground natural = natural
ground unknown = unknown
ground (variable-of _) = unknown
ground (function a b) = function (ground a) (ground b)

data Closed : Type → Set where
  natural : Closed natural
  unknown : Closed unknown
  function : ∀ {a b} → Closed a → Closed b → Closed (function a b)

closed : ∀ type → Closed (ground type)
closed natural = natural
closed unknown = unknown
closed (variable-of _) = unknown
closed (function a b) = function (closed a) (closed b)

unchanged : ∀ {type} → Closed type → ground type ≡ type
unchanged natural = refl
unchanged unknown = refl
unchanged (function a b) rewrite unchanged a | unchanged b = refl
