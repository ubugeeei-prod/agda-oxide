{-# OPTIONS --safe --without-K #-}

module head_records where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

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
