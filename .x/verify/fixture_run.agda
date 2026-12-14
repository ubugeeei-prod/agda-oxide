{-# OPTIONS --safe --without-K #-}

module fixture_run where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A fixture run yields an exit code only when ag2o finished. A timeout or
-- a signal is an infrastructure failure, never a checking verdict.

data Status : Set where
  exited : Nat → Status
  timed-out : Status
  signaled : Nat → Status

data Reason : Set where
  timeout : Reason
  signal : Nat → Reason

data Exit : Set where
  code : Nat → Exit
  unfinished : Reason → Exit

exit-code : Status → Exit
exit-code (exited n) = code n
exit-code timed-out = unfinished timeout
exit-code (signaled s) = unfinished (signal s)

-- Every exit code comes from a finished run, and keeps its value.
finished : ∀ status n → exit-code status ≡ code n → status ≡ exited n
finished (exited m) n refl = refl
finished timed-out n ()
finished (signaled s) n ()

-- The model takes the process status as input. Running ag2o and removing
-- the fixture root from its output are covered by the executable cases.
