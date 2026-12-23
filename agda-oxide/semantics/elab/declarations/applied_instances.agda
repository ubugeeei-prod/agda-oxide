{-# OPTIONS --safe --without-K #-}

module applied_instances where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

-- [R {{...}}] names the fields of a record at a receiver found by instance
-- search. Only the receiver's binder changes.
record Pointed (A : Set) : Set where
  field point : A

module Member = Pointed

instance-point : ∀ {A : Set} {{receiver : Pointed A}} → A
instance-point {{receiver}} = Member.point receiver

agrees : ∀ {A : Set} (receiver : Pointed A) →
  instance-point {{receiver}} ≡ Member.point receiver
agrees receiver = refl

instance
  number : Pointed Nat
  number = record { point = 3 }

found : suc instance-point ≡ 4
found = refl
