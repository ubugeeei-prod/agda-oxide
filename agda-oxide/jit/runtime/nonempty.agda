{-# OPTIONS --safe --without-K #-}
module nonempty where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Vec : Nat → Set where
  nil : Vec zero
  cons : ∀ {n} → Nat → Vec n → Vec (suc n)

firstOrZero : ∀ {n} → Bool → Vec (suc n) → Nat
firstOrZero false xs = zero
firstOrZero true (cons x xs) = x

specialize : Bool → Nat → Nat
specialize false x = zero
specialize true x = x

projection : ∀ {n} b x (xs : Vec n) → firstOrZero b (cons x xs) ≡ specialize b x
projection false x xs = refl
projection true x xs = refl

-- The two index projections of a nonempty vector survive removal of its spine.
indexOrLength : ∀ {n} → Bool → Vec (suc n) → Nat
indexOrLength {n} false xs = n
indexOrLength true (cons {k} x xs) = suc k

selectIndex : Bool → Nat → Nat
selectIndex false n = n
selectIndex true n = suc n

descriptor-index : ∀ {n} b x (xs : Vec n) →
  indexOrLength b (cons x xs) ≡ selectIndex b n
descriptor-index false x xs = refl
descriptor-index true x xs = refl
