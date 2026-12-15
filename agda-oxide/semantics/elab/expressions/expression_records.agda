{-# OPTIONS --safe --without-K #-}

module expression_records where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module InferredRecord where
  module Qualified where
    record Witness (A : Set) : Set where
      field
        element : A
        equality : element ≡ element

  example : Qualified.Witness ℕ
  example = witness
    where witness = record { element = 3 ; equality = refl }

  computes : Qualified.Witness.element example ≡ 3
  computes = refl

module RecordUpdates where
  record Pair (A : Set) : Set where
    field first second : A

  make : ℕ → Pair ℕ
  make n = record { first = n ; second = 7 }

  replace-first : ℕ → Pair ℕ
  replace-first n = record (make n) { first = 1 }

  replaced : (n : ℕ) → Pair.first (replace-first n) ≡ 1
  replaced n = refl

  retained : (n : ℕ) → Pair.second (replace-first n) ≡ 7
  retained n = refl

  data Size : ℕ → Set where
    here : (n : ℕ) → Size n

  record Sized : Set where
    field
      {length} : ℕ
      size : Size length

  original : Sized
  original = record { size = here 2 }

  short : Sized
  short = record original { size = here 1 }

  inferred-index : Sized.length short ≡ 1
  inferred-index = refl

  repeat : ℕ → Pair ℕ
  repeat zero = make 0
  repeat (suc n) = record (repeat n) { first = n }

  retained-by-recursion : Pair.second (repeat 2) ≡ 7
  retained-by-recursion = refl

module InferredRecordInstance where
  record Box : Set where
    constructor box
    field
      ⦃ chosen ⦄ : ℕ
      value : ℕ

  instance
    current : ℕ
    current = 1

  original : Box
  original = box ⦃ 2 ⦄ 3

  inferred-instance : Box.chosen (record original { value = 4 }) ≡ 1
  inferred-instance = refl
