{-# OPTIONS --safe --without-K #-}

module native_build where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An incremental verification reuses Dune's results; a full one forces
-- every action again; an uncached one also bypasses Dune's shared cache.

data Verification : Set where
  incremental full uncached : Verification

forces : Verification → Bool
forces incremental = false
forces full = true
forces uncached = true

bypasses-cache : Verification → Bool
bypasses-cache incremental = false
bypasses-cache full = false
bypasses-cache uncached = true

_⇒_ : Bool → Bool → Bool
true ⇒ b = b
false ⇒ b = true

-- Bypassing the cache always forces a rerun, so a cached result can never
-- stand in for a check that should run uncached.
bypass-forces : ∀ mode → (bypasses-cache mode ⇒ forces mode) ≡ true
bypass-forces incremental = refl
bypass-forces full = refl
bypass-forces uncached = refl

-- A background build is reaped once: stopping a reaped build leaves its
-- status alone.
data Status : Set where
  running : Status
  exited : Status
  interrupted : Status

stop : Status → Status
stop running = interrupted
stop exited = exited
stop interrupted = interrupted

stop-idempotent : ∀ status → stop (stop status) ≡ stop status
stop-idempotent running = refl
stop-idempotent exited = refl
stop-idempotent interrupted = refl

-- The model abstracts the processes and their logs. Spawning, reaping,
-- and replaying the logs are covered by the executable cases.
