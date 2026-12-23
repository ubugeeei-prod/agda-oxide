{-# OPTIONS --safe --without-K #-}

module definition_groups where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair using (fst; snd)

-- Defining a function by clauses for the fields of its result gives each
-- field a function of its own.
split : {A B C : Set} (f : A → B) (g : A → C) → A → Pair B C
fst (split f g a) = f a
snd (split f g a) = g a

whole : {A B C : Set} (f : A → B) (g : A → C) → A → Pair B C
whole f g a = f a , g a

-- With eta, the fields determine the whole value.
same : {A B C : Set} (f : A → B) (g : A → C) → ∀ a → split f g a ≡ whole f g a
same f g a = refl

-- A result family stuck on an argument exposes its record only after the
-- split, so the constructor patterns come before the projections.
Result : ℕ → Set
Result zero = ℕ
Result (suc n) = Pair ℕ (Result n)

count : ∀ n → Result n
count zero = zero
fst (count (suc n)) = n
snd (count (suc n)) = count n

count-suc : ∀ n → count (suc n) ≡ (n , count n)
count-suc n = refl
