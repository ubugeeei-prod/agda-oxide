{-# OPTIONS --safe --without-K #-}

module test_run where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- The worker publishes a final status before it releases its lock.
-- Observing a final record takes precedence over the lock state.
data Record : Set where
  pending : Record
  finished : Nat → Record

data Observation : Set where
  running interrupted : Observation
  complete : Nat → Observation

observe : Record → Bool → Observation
observe pending true = running
observe pending false = interrupted
observe (finished code) active = complete code

published-status : ∀ code active →
  observe (finished code) active ≡ complete code
published-status code active = refl

-- A running query and a child exiting with code 3 have different meanings,
-- even though their numerical status at the CLI coincides.
needs-wait : Observation → Bool
needs-wait running = true
needs-wait interrupted = false
needs-wait (complete code) = false

wait-only-while-active : ∀ receipt active →
  needs-wait (observe receipt active) ≡ true → active ≡ true
wait-only-while-active pending true p = refl
wait-only-while-active pending false ()
wait-only-while-active (finished code) active ()
