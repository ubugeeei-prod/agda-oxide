{-# OPTIONS --safe --without-K #-}

module positivity_links where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

-- Definitions are linked when either mentions the other.
module Links (Mentions : ℕ → ℕ → Set) where
  Linked : ℕ → ℕ → Set
  Linked a b = Mentions a b ⊎ Mentions b a

  data Reachable (a : ℕ) : ℕ → Set where
    start : Reachable a a
    step : ∀ {b c} → Reachable a b → Linked b c → Reachable a c

  -- A walk of mentions, as the occurrence graph follows them.
  data Walk (a : ℕ) : ℕ → Set where
    here : Walk a a
    along : ∀ {b c} → Walk a b → Mentions b c → Walk a c

  -- Every definition on a walk from a datatype is reached from it, so the
  -- group leaves out no function that its cycles pass through.
  walk-reachable : ∀ {a b} → Walk a b → Reachable a b
  walk-reachable here = start
  walk-reachable (along walk mention) =
    step (walk-reachable walk) (left mention)

  -- So is every definition from which a walk leads to the datatype.
  into : ∀ {a b c} → Reachable c b → Walk a b → Reachable c a
  into reached here = reached
  into reached (along walk mention) = into (step reached (right mention)) walk

  walk-to : ∀ {a b} → Walk a b → Reachable b a
  walk-to walk = into start walk
