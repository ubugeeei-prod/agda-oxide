{-# OPTIONS --safe --without-K #-}

module proof_stamp where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A specification check is skipped only in incremental mode, and only when
-- the stamp for its current inputs exists. A full run checks everything
-- again and may refresh stamps; an uncached run neither reads nor writes
-- them.

data Mode : Set where
  incremental full uncached : Mode

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

skipped : Mode → Bool → Bool
skipped incremental stamped = stamped
skipped full stamped = false
skipped uncached stamped = false

writes-stamps : Mode → Bool
writes-stamps incremental = true
writes-stamps full = true
writes-stamps uncached = false

-- Without a stamp nothing is skipped, whatever the mode.
unstamped-runs : ∀ mode → skipped mode false ≡ false
unstamped-runs incremental = refl
unstamped-runs full = refl
unstamped-runs uncached = refl

-- A full run checks every specification.
full-runs : ∀ stamped → skipped full stamped ≡ false
full-runs stamped = refl

-- A stamp is written after a pass only when the inputs read before the
-- check still match the inputs read after it.
record-stamp : Mode → Bool → Bool → Bool
record-stamp mode passed unchanged = writes-stamps mode ∧ (passed ∧ unchanged)

edited-not-recorded : ∀ mode passed → record-stamp mode passed false ≡ false
edited-not-recorded incremental true = refl
edited-not-recorded incremental false = refl
edited-not-recorded full true = refl
edited-not-recorded full false = refl
edited-not-recorded uncached passed = refl

failed-not-recorded : ∀ mode unchanged → record-stamp mode false unchanged ≡ false
failed-not-recorded incremental unchanged = refl
failed-not-recorded full unchanged = refl
failed-not-recorded uncached unchanged = refl

-- The model takes the stamp lookup and the input comparison as Booleans.
-- Digests, the argument vector, and the file traversal are covered by the
-- executable cases.
