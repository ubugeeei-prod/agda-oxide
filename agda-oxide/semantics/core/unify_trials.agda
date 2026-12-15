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
