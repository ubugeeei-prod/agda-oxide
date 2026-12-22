{-# OPTIONS --safe --without-K #-}

module rewriting_patterns where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A pattern under lambdas either names a local or solves a variable by a
-- function of that local.
data Pattern : Set where
  bound : Pattern
  solve : Pattern
  node : Pattern → Pattern → Pattern

module Match (Value : Set) (_·_ : Value → Value → Value) where

  -- The function that a pattern denotes once its variable is solved.
  denote : Pattern → (Value → Value) → Value → Value
  denote bound h x = x
  denote solve h x = h x
  denote (node p q) h x = denote p h x · denote q h x

  -- A match at every argument gives equal results for the matched function
  -- and the instantiated pattern. Eta then identifies the functions.
  record Matches (p : Pattern) (f h : Value → Value) : Set where
    field at : ∀ x → denote p h x ≡ f x

  open Matches public using (at)

  cong : ∀ (g : Value → Value) {a b} → a ≡ b → g a ≡ g b
  cong g refl = refl

  applied : ∀ {p f h} (g : Value → Value) → Matches p f h →
    ∀ x → g (denote p h x) ≡ g (f x)
  applied g m x = cong g (at m x)

  variable-matches : ∀ f → Matches solve f f
  at (variable-matches f) x = refl
