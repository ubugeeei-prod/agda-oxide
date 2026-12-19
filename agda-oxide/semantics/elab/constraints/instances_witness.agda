{-# OPTIONS --safe --without-K #-}

module instances_witness where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

-- At a fixed layer the specialized and general records have one type.
module Actions (S R : Nat → Nat → Set)
               (op : ∀ {n a b} → S b n → R a b → S a n)
               (rel : ∀ {n a b} → R b n → R a b → R a n) where
  record Action (A : Nat → Set) : Set where
    field act : ∀ {a b} → A b → R a b → A a

  family : Nat → Bool → Nat → Set
  family n false m = R m n
  family n true  m = S m n

  run : ∀ {n} i {a b} → family n i b → R a b → family n i a
  run false s r = rel s r
  run true  s r = op s r

  direct : (n : Nat) → Action (λ m → S m n)
  direct n = record { act = op }

  general : (n : Nat) (i : Bool) → Action (family n i)
  general n i = record { act = run i }

  same-witness : (n : Nat) → direct n ≡ general n true
  same-witness n = refl
