{-# OPTIONS --safe --without-K #-}

module cursor where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The bridge learns the cursor from the editor's messages. A message
-- states the cursor (ag2o/cursor), implies one (a hover, an edit), or
-- says nothing about it. Once the editor has stated a cursor, implied
-- positions no longer move it: a client that states its cursor is exact.

data Observation : Set where
  stated : Nat → Observation
  implied : Nat → Observation
  silent : Observation

record Tracker : Set where
  constructor tracker
  field
    cursor : Maybe Nat
    explicit : Bool

open Tracker using (cursor; explicit)

observe : Tracker → Observation → Tracker
observe t (stated p) = tracker (just p) true
observe (tracker c true) (implied _) = tracker c true
observe (tracker c false) (implied p) = tracker (just p) false
observe t silent = t

stated-moves : ∀ t p → cursor (observe t (stated p)) ≡ just p
stated-moves t p = refl

-- After a stated cursor, no implied position changes it.
stated-dominates : ∀ t p q → observe (observe t (stated p)) (implied q) ≡ observe t (stated p)
stated-dominates t p q = refl

explicit-stays : ∀ t o → explicit t ≡ true → explicit (observe t o) ≡ true
explicit-stays t (stated p) _ = refl
explicit-stays (tracker c true) (implied q) refl = refl
explicit-stays (tracker c false) (implied q) ()
explicit-stays t silent e = e

-- Without a stated cursor, the latest implied position is the cursor.
implied-follows : ∀ c p → cursor (observe (tracker c false) (implied p)) ≡ just p
implied-follows c p = refl
