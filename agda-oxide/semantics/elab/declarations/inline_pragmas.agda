{-# OPTIONS --safe --without-K #-}

module inline_pragmas where

open import Agda.Builtin.Nat using (_+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A constructor can be marked for inlining when its record has eta or cannot
-- be matched on. NOINLINE takes the mark back.

data Word : Set where
  inline noinline : Word

data Mode : Set where
  not-inline inline-eta inline-non-eta : Mode

data Outcome : Set where
  marked : Mode → Outcome
  useless : Outcome

mark : (eta unmatchable : Bool) → Word → Outcome
mark false false _ = useless
mark _ _ noinline = marked not-inline
mark true _ inline = marked inline-eta
mark false true inline = marked inline-non-eta

-- Both words apply to the same constructors.
data Applies : Outcome → Set where
  applies : ∀ {mode} → Applies (marked mode)

cancels : ∀ eta unmatchable → Applies (mark eta unmatchable inline) →
  mark eta unmatchable noinline ≡ marked not-inline
cancels false false ()
cancels false true _ = refl
cancels true false _ = refl
cancels true true _ = refl

-- Inlining a function does not change what it computes.
module _ where
  twice : ℕ → ℕ
  twice n = n + n
  {-# INLINE twice #-}

  inlined : ∀ n → twice (twice n) ≡ (n + n) + (n + n)
  inlined n = refl

-- Name resolution and coinductive constructors are covered by the executable
-- cases.
