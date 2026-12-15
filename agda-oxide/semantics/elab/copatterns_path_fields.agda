{-# OPTIONS --safe --without-K #-}

module copatterns_path_fields where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module FieldBoundaries where
  record Stream : Set where
    coinductive
    constructor cons
    field
      hd : ℕ
      tl : Stream
  open Stream using (hd; tl)

  -- Check both observations of the constructor endpoint. The tail
  -- remains a whole stream and no equality of streams by eta is used.
  head-boundary : ∀ s → hd (cons (hd s) (tl s)) ≡ hd s
  head-boundary s = refl

  tail-boundary : ∀ s → tl (cons (hd s) (tl s)) ≡ tl s
  tail-boundary s = refl
