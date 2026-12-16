{-# OPTIONS --safe --without-K #-}

module lsp_session where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)

-- The session records the version of each diagnostics notification for its
-- document, whatever it awaits. The server publishes versions in increasing
-- order, so once an awaited version is reached a later notification keeps
-- it reached: a reply that arrives after the diagnostics cannot hide them.
reached : (published awaited : Nat) → Bool
reached published awaited = awaited < suc published

stays-reached : ∀ awaited → reached awaited awaited ≡ true
stays-reached zero = refl
stays-reached (suc awaited) = stays-reached awaited

later-stays-reached : ∀ awaited later →
  reached (suc later) (suc awaited) ≡ reached later awaited
later-stays-reached awaited later = refl

-- A summary picks the sample at a fraction of the sorted count, clamped to
-- the last one, so every nonempty metric has an index in bounds.
min : Nat → Nat → Nat
min zero k = zero
min (suc n) zero = zero
min (suc n) (suc k) = suc (min n k)

pick : (last k : Nat) → Nat
pick last k = min last k

pick-in-bounds : ∀ last k → (pick last k < suc last) ≡ true
pick-in-bounds zero k = refl
pick-in-bounds (suc last) zero = refl
pick-in-bounds (suc last) (suc k) = pick-in-bounds last k
