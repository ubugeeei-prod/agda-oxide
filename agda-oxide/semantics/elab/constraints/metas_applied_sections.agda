{-# OPTIONS --safe --without-K #-}

module metas_applied_sections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)

sym : {a b : Level} → a ≡ b → b ≡ a
sym refl = refl

trans : {a b c : Level} → a ≡ b → b ≡ c → a ≡ c
trans refl eq = eq

-- When two comparisons at one endpoint have the same left side,
-- the endpoint itself must agree with the required level.
endpoint : {a b : Level}
         → (b ⊔ a) ≡ b → (b ⊔ a) ≡ a → b ≡ a
endpoint bound exact = trans (sym bound) exact

-- A constant candidate satisfies both the generic join and the
-- equation at the application. This does not assert uniqueness.
constant : {X : Set} → Level → X → Level
constant a _ = a

section-join : {X : Set} (a : Level) (x : X) → (constant a x ⊔ a) ≡ a
section-join a x = refl

applied : {X : Set} (a : Level) (x : X) → constant a x ≡ a
applied a x = refl
