{-# OPTIONS --safe --without-K #-}

module definition_translation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)

-- A constructor on the right side of a clause becomes one copattern for each
-- field. The projections compute as they did before.
record Pair (A B : Set) : Set where
  no-eta-equality
  constructor pair
  field
    first : A
    second : B

module Translation {X A B : Set} (f : X → A) (g : X → B) where
  written : X → Pair A B
  written x = pair (f x) (g x)

  translated : X → Pair A B
  Pair.first (translated x) = f x
  Pair.second (translated x) = g x

  same-first : ∀ x → Pair.first (translated x) ≡ Pair.first (written x)
  same-first x = refl

  same-second : ∀ x → Pair.second (translated x) ≡ Pair.second (written x)
  same-second x = refl

-- A field can itself be such a constructor under one with eta.
record Box (A : Set) : Set where
  constructor box
  field content : A

nested : ℕ → Box (Pair ℕ ℕ)
Pair.first (Box.content (nested n)) = n
Pair.second (Box.content (nested n)) = suc n

nested-second : ∀ n → Pair.second (Box.content (nested n)) ≡ suc n
nested-second n = refl
