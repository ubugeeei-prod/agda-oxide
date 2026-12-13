{-# OPTIONS --safe --without-K #-}

-- Expanding a definition requires an earlier checked declaration. Natural
-- self calls are kept as edges and specialized only on a decreasing tuple.

module scalar where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_; _-_)

not : Bool → Bool
not true = false
not false = true

_&&_ : Bool → Bool → Bool
true && b = b
false && b = false

admit : (first count owner id : Nat) → Bool
admit first count owner id = not (id < first) && ((id < count) && (id < owner))

irreflexive : (n : Nat) → (n < n) ≡ false
irreflexive zero = refl
irreflexive (suc n) = irreflexive n

-- A first differing argument must decrease. In particular, passing the
-- predecessor exposed by a successor branch suffices at that position.
predecessor-decreases : (n : Nat) → (n < suc n) ≡ true
predecessor-decreases zero = refl
predecessor-decreases (suc n) = predecessor-decreases n

and-false : (b : Bool) → (b && false) ≡ false
and-false true = refl
and-false false = refl

self-refused : (first count id : Nat) → admit first count id id ≡ false
self-refused first count id
  rewrite irreflexive id | and-false (id < count) = and-false (not (id < first))

before-first-refused :
  (first count owner id : Nat) → (id < first) ≡ true →
  admit first count owner id ≡ false
before-first-refused first count owner id below rewrite below = refl

-- A successful closed expansion records its cost in single visits. Reusing
-- the value charges that cost against the current traversal's remaining fuel.
visit : (cost fuel : Nat) → Maybe Nat
visit zero fuel = just fuel
visit (suc cost) zero = nothing
visit (suc cost) (suc fuel) = visit cost fuel

remaining : Bool → Nat → Maybe Nat
remaining true  n = nothing
remaining false n = just n

charge : (cost fuel : Nat) → Maybe Nat
charge cost fuel = remaining (fuel < cost) (fuel - cost)

charge-agrees : (cost fuel : Nat) → charge cost fuel ≡ visit cost fuel
charge-agrees zero zero = refl
charge-agrees zero (suc fuel) = refl
charge-agrees (suc cost) zero = refl
charge-agrees (suc cost) (suc fuel) = charge-agrees cost fuel
