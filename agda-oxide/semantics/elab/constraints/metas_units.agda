{-# OPTIONS --safe --without-K #-}

module metas_units where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A record without fields has one value, and a record whose only field
-- has such a type has one value as well. A pruned hole of either type is
-- solved without looking at the solution it was pruned from.
record Unit : Set where
  constructor unit

record Wrap (A : Set) : Set where
  constructor wrap
  field contents : A

open Wrap using (contents)

unique : (x : Unit) → x ≡ unit
unique x = refl

wrapped : (w : Wrap Unit) → w ≡ wrap unit
wrapped w = refl

-- The value under a binder does not mention the binder.
pruned : {A : Set} (f : A → Wrap Unit) → f ≡ (λ _ → wrap unit)
pruned f = refl

-- An open field remains when the wrapped type has more than one value.
remaining : {A : Set} (w : Wrap A) → w ≡ wrap (contents w)
remaining w = refl
