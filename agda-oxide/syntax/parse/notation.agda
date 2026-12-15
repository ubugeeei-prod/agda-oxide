{-# OPTIONS --safe --without-K #-}

module notation where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat)

-- After an implicit parameter label and equals sign, distinguish
-- a missing name from a name with a different spelling.
data Result : Set where
  parameter missing renamed : Nat → Result

labelled : Nat → Maybe Bool → Result
labelled token nothing = missing token
labelled token (just false) = renamed token
labelled token (just true) = parameter token

location : Result → Nat
location (parameter token) = token
location (missing token) = token
location (renamed token) = token

second-token : ∀ token spelling →
  location (labelled token spelling) ≡ token
second-token token nothing = refl
second-token token (just false) = refl
second-token token (just true) = refl

accepted-name : ∀ token spelling →
  labelled token spelling ≡ parameter token → spelling ≡ just true
accepted-name token nothing ()
accepted-name token (just false) ()
accepted-name token (just true) _ = refl
