{-# OPTIONS --safe --without-K #-}

module unify_trials where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model the observable state stored at entry to a conversion trial.
-- The implementation retains consumed fuel across a restored snapshot.
record TrialState (Snapshot Fuel : Set) : Set where
  constructor state
  field
    snapshot : Snapshot
    fuel : Fuel

data Outcome : Set where
  fits different waits : Outcome

finish : ∀ {Snapshot Fuel} → Outcome → Bool → TrialState Snapshot Fuel →
         TrialState Snapshot Fuel → TrialState Snapshot Fuel
finish fits true before after = after
finish fits false (state saved _) (state _ remaining) = state saved remaining
finish different _ (state saved _) (state _ remaining) = state saved remaining
finish waits _ (state saved _) (state _ remaining) = state saved remaining

test-restores : ∀ {Snapshot Fuel} (before after : TrialState Snapshot Fuel) →
                TrialState.snapshot (finish fits false before after) ≡
                TrialState.snapshot before
test-restores (state _ _) (state _ _) = refl

wait-restores : ∀ {Snapshot Fuel} (commit : Bool)
                (before after : TrialState Snapshot Fuel) →
                TrialState.snapshot (finish waits commit before after) ≡
                TrialState.snapshot before
wait-restores _ (state _ _) (state _ _) = refl

outer-failure-restores : ∀ {Snapshot Fuel} (commit : Bool)
                         (outer nested result : TrialState Snapshot Fuel) →
                         TrialState.snapshot
                           (finish different commit outer (finish fits true nested result)) ≡
                         TrialState.snapshot outer
outer-failure-restores _ (state _ _) _ (state _ _) = refl

fuel-is-consumed : ∀ {Snapshot Fuel} (commit : Bool) (outcome : Outcome)
                   (before after : TrialState Snapshot Fuel) →
                   TrialState.fuel (finish outcome commit before after) ≡
                   TrialState.fuel after
fuel-is-consumed true fits _ _ = refl
fuel-is-consumed false fits (state _ _) (state _ _) = refl
fuel-is-consumed _ different (state _ _) (state _ _) = refl
fuel-is-consumed _ waits (state _ _) (state _ _) = refl

-- Summarize new direct equations above the saved queue. An endpoint
-- tag is relative to the same family, context and argument depth.
data Pending : Set where
  clean direct atZero atOne both blocked : Pending

extend : Pending → Pending → Pending
extend blocked _ = blocked
extend clean suffix = suffix
extend atZero atOne = both
extend atOne atZero = both
extend earlier clean = earlier
extend _ _ = blocked

resolve : Pending → Bool → Outcome
resolve clean _ = fits
resolve blocked _ = waits
resolve _ true = fits
resolve _ false = waits

pair-retried : resolve (extend atZero atOne) true ≡ fits
pair-retried = refl

third-blocks : ∀ solved → resolve (extend both direct) solved ≡ waits
third-blocks _ = refl

-- Once blocked, no suffix or successful retry can save this trial.
irrecoverable : ∀ suffix solved → resolve (extend blocked suffix) solved ≡ waits
irrecoverable _ _ = refl

early-exit : ∀ {Snapshot Fuel} (before early late : TrialState Snapshot Fuel)
             suffix solved →
  TrialState.snapshot (finish different true before early) ≡
  TrialState.snapshot (finish (resolve (extend blocked suffix) solved) true before late)
early-exit (state _ _) (state _ _) (state _ _) _ _ = refl
