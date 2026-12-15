{-# OPTIONS --safe --without-K #-}

module termination_calls where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import termination_compare using (_<_; <-base; <-step; <-wf)
open import termination_shape using (module ForcedShape)

-- In a finite observation of a coinductive value, producing one more
-- field than the call consumes leaves a strictly smaller observation.
-- An interval pattern changes neither depth. Observing one matching
-- projection cancels the guard, even across interval applications.
module GuardDepth where
  open import Agda.Builtin.Nat using (_+_)

  remaining : ∀ produced consumed budget →
    consumed < produced → consumed + budget < produced + budget
  remaining (suc produced) .produced budget <-base = <-base
  remaining (suc produced) consumed budget (<-step p) =
    <-step (remaining produced consumed budget p)

  cancel : ∀ depth budget → depth + budget < depth + budget →
    ForcedShape.Impossible
  cancel depth budget = ForcedShape.no-cycle (depth + budget) (<-wf (depth + budget))
