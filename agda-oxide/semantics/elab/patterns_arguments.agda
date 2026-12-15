{-# OPTIONS --safe --without-K #-}

module patterns_arguments where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringUncons)
open import Agda.Builtin.Sigma using (_,_)

module TrailingFields where
  data Four : Set where
    _·_ : ℕ → ℕ → {pivot : ℕ} → ℕ → Four

  pick : Four → ℕ
  pick ((x · y) {pivot = z} t) = z

  position : ∀ x y z t → pick ((x · y) {z} t) ≡ z
  position x y z t = refl

module LiteralPatterns where
  classify : String → ℕ
  classify "" = 1
  classify "猫" = 2
  classify "犬" = 3
  classify "pine" = 4
  classify _ = 0

  character : Char → ℕ
  character 'a' = 1
  character '😀' = 2
  character _ = 0

  suffix : String → ℕ
  suffix input with primStringUncons input
  ... | nothing = 0
  ... | just (_ , rest) = classify rest

  empty : classify "" ≡ 1
  empty = refl

  different : classify "pine" ≡ 4
  different = refl

  fallback : classify "bird" ≡ 0
  fallback = refl

  scalar : character '😀' ≡ 2
  scalar = refl

  slice : suffix "😀犬" ≡ 3
  slice = refl

module Qualified where
  data Triple : Set where
    _◁_▷_ : ℕ → ℕ → ℕ → Triple

first-qualified : Qualified.Triple → ℕ
first-qualified (x Qualified.◁ y ▷ z) = x

first-qualified-β : first-qualified (zero Qualified.◁ suc zero ▷ zero) ≡ zero
first-qualified-β = refl

-- A record pattern names the fields it matches. The written names select
-- the record, the fields are matched in declaration order, and every field
-- that is not written is a wildcard, including a hidden one.
module RecordPatterns where
  open import Agda.Builtin.Nat using (_+_)

  record Pair : Set where
    constructor pair
    field
      fst : ℕ
      snd : ℕ

  record Sized : Set where
    field
      {count} : ℕ
      value : ℕ

  swap : Pair → Pair
  swap record { snd = b ; fst = a } = record { fst = b ; snd = a }

  first : Pair → ℕ
  first record { fst = a } = a

  total : Sized → ℕ
  total record { value = v ; count = n } = n + v

  value-only : Sized → ℕ
  value-only record { value = v } = v

  nested : Pair → Pair → ℕ
  nested record { fst = suc a } record { snd = b } = a + b
  nested record { fst = zero } _ = 0

  _ : swap (pair 1 2) ≡ pair 2 1
  _ = refl

  _ : first (pair 3 4) ≡ 3
  _ = refl

  _ : total (record { count = 3 ; value = 4 }) ≡ 7
  _ = refl

  _ : value-only (record { count = 3 ; value = 4 }) ≡ 4
  _ = refl

  _ : nested (pair 5 0) (pair 0 6) ≡ 10
  _ = refl

-- A constructor determined by the equality field can bind its argument
-- without an independent case split on the index.
module ForcedHead where
  data Witness (n : ℕ) : Set where
    pair : (k : ℕ) → n ≡ suc k → Witness n

  pred : {n : ℕ} → Witness n → ℕ
  pred {.suc k} (pair k refl) = k

  compute : ∀ k → pred (pair k refl) ≡ k
  compute k = refl

  recover : ∀ {n} (w : Witness n) → suc (pred w) ≡ n
  recover {.suc k} (pair k refl) = refl
