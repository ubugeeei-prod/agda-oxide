{-# OPTIONS --safe --without-K #-}

module reflection_trials where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Only a rolled-back trial may leave the two fresh slots for an
-- unknown context domain unassigned. Other obligations must settle.
data Pending : Set where
  none local-pair other : Pending

allowed : Bool → Pending → Bool
allowed _     none       = true
allowed false local-pair = true
allowed true  local-pair = false
allowed _     other      = false

local-requires-rollback : (commit : Bool)
                        → allowed commit local-pair ≡ true
                        → commit ≡ false
local-requires-rollback false _ = refl
local-requires-rollback true ()

other-stays-pending : (commit : Bool) → allowed commit other ≡ false
other-stays-pending _ = refl
