{-# OPTIONS --safe --without-K #-}

module elab_session where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A session keeps the status of every module it has met. A module is checked
-- at most once, and a module that imports itself, directly or through
-- others, is an error.

data Status : Set where
  unseen checking checked : Status

-- What a request for a module does: start checking it, refuse a cycle, or
-- reuse the earlier result.
data Action : Set where
  start cycle reuse : Action

request : Status → Action
request unseen = start
request checking = cycle
request checked = reuse

-- The status after the action completes.
after : Status → Maybe Status
after unseen = just checked
after checking = nothing
after checked = just checked

-- A module that is being checked cannot be requested again.
cycle-refused : after checking ≡ nothing
cycle-refused = refl

-- A finished module is reused: a second request changes nothing.
reuse-stable : ∀ s t → after s ≡ just t → after t ≡ just t
reuse-stable unseen .checked refl = refl
reuse-stable checked .checked refl = refl

-- Only an unseen module is ever checked.
start-only-unseen : ∀ s → request s ≡ start → s ≡ unseen
start-only-unseen unseen p = refl
