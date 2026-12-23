{-# OPTIONS --safe --without-K #-}

module written_records where

open import Agda.Builtin.Nat using (_==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

open import head_records using (==-refl)

-- The input to the choice contains only visible records with the
-- requested fields. Multiple paths to a single identity leave it unique.
module RecordChoice where
  data Selection : Set where
    absent : Selection
    one : ℕ → Selection
    several : Selection

  add : Selection → ℕ → Selection
  add absent next = one next
  add several next = several
  add (one chosen) next with chosen == next
  ... | true = one chosen
  ... | false = several

  repeated : ∀ id → add (one id) id ≡ one id
  repeated id rewrite ==-refl id = refl

  distinct : ∀ chosen next → (chosen == next) ≡ false →
    add (one chosen) next ≡ several
  distinct chosen next different rewrite different = refl

-- Written assignments are consumed by name. The first one to a field gives
-- its value, and what is left over is repeated or unknown.
module Assignments (Value : Set) where
  data Fields : Set where
    [] : Fields
    _≔_,_ : ℕ → Value → Fields → Fields

  data Found : Set where
    missing : Found
    found : Value → Found

  first : ℕ → Fields → Found
  first name [] = missing
  first name (field′ ≔ value , rest) with name == field′
  ... | true = found value
  ... | false = first name rest

  first-wins : ∀ name value rest → first name (name ≔ value , rest) ≡ found value
  first-wins name value rest rewrite ==-refl name = refl

  other-names-do-not-matter : ∀ name other value rest → (name == other) ≡ false →
    first name (other ≔ value , rest) ≡ first name rest
  other-names-do-not-matter name other value rest different
    rewrite different = refl
