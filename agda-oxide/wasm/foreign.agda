{-# OPTIONS --safe --without-K #-}

module foreign where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Signature positions for callback and erased arguments and unit results.
data Position : Set where
  argument result : Position

data Kind : Set where
  callback erased unit : Kind

allowed : Position → Kind → Bool
allowed argument callback = true
allowed argument erased = true
allowed argument unit = false
allowed result callback = false
allowed result erased = false
allowed result unit = true

accepts-callback : allowed argument callback ≡ true
accepts-callback = refl

rejects-callback : allowed result callback ≡ false
rejects-callback = refl
