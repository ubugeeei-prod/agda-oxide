{-# OPTIONS --safe --without-K #-}

module size_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)

data Role : Set where
  size-universe size smaller-size successor infinity maximum : Role

data Definition : Set where
  sort postulated : Definition

definition : Role → Definition
definition size-universe = sort
definition size = postulated
definition smaller-size = postulated
definition successor = postulated
definition infinity = postulated
definition maximum = postulated

-- Only the universe of sizes computes. Sizes themselves stay rigid.
only-universe-computes : ∀ role → definition role ≡ sort → role ≡ size-universe
only-universe-computes size-universe _ = refl
only-universe-computes size ()
only-universe-computes smaller-size ()
only-universe-computes successor ()
only-universe-computes infinity ()
only-universe-computes maximum ()
