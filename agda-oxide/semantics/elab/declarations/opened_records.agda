{-# OPTIONS --safe --without-K #-}

module opened_records where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

record Box (A : Set) (x : A) : Set where
  field
    value : A
    same : value ≡ x

-- The module of a record takes its parameters, hidden, and a receiver.
module Explicit {A : Set} {x : A} (box : Box A x) = Box {A} {x} box

-- The receiver's type determines the parameters, for a variable and for an
-- earlier field of the record under construction.
module _ {A : Set} {x : A} (box : Box A x) where

  open Box box using (value; same)

  same-field : value ≡ Explicit.value box
  same-field = refl

  law : value ≡ x
  law = same

record Outer (n : Nat) : Set where
  field inner : Box Nat n
  open Box inner using (value; same)
  field again : value ≡ n

  checked : value ≡ n
  checked = same
