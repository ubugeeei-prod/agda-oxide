{-# OPTIONS --safe --without-K #-}

module example_copy where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- What copying one bundled example does to the file at its destination.
-- A missing file is written; an identical one is left alone; a different
-- one is a problem, unless forced, when it is backed up and replaced.
data Existing : Set where
  missing same different : Existing

data Action : Set where
  write keep refuse replace : Action

copy : Bool → Existing → Action
copy _ missing = write
copy _ same = keep
copy false different = refuse
copy true different = replace

-- A user's edited copy is never overwritten without force.
data _≢-replace : Action → Set where
  write-safe : write ≢-replace
  keep-safe : keep ≢-replace
  refuse-safe : refuse ≢-replace

unforced-keeps-edits : ∀ e → copy false e ≢-replace
unforced-keeps-edits missing = write-safe
unforced-keeps-edits same = keep-safe
unforced-keeps-edits different = refuse-safe

-- Copying again changes nothing: a written or replaced file is kept.
after : Action → Existing
after write = same
after keep = same
after refuse = different
after replace = same

written-then-kept : ∀ f → copy f (after (copy f missing)) ≡ keep
written-then-kept f = refl

replaced-then-kept : copy true (after (copy true different)) ≡ keep
replaced-then-kept = refl
