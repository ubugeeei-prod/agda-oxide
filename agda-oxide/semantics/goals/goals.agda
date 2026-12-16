{-# OPTIONS --safe --without-K #-}

module goals where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the goal list. Every interaction point of the source is
-- listed once, in source order, whether or not the editor check reached
-- it: reaching a goal only adds its printed type. goals_test.ml checks the
-- native collection; this model does not prove it.

record Goal (Info : Set) : Set where
  constructor goal
  field
    number : Nat
    info : Info

module Listing {Info : Set} (unreached : Info) (lookup : Nat → Maybe Info) where

  -- An unreached goal keeps a placeholder.
  info : Maybe Info → Info
  info nothing = unreached
  info (just i) = i

  list : Nat → List Nat → List (Goal Info)
  list n [] = []
  list n (_ ∷ holes) = goal n (info (lookup n)) ∷ list (suc n) holes

  length : {A : Set} → List A → Nat
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  -- Every hole is listed, reached or not.
  complete : ∀ n holes → length (list n holes) ≡ length holes
  complete n [] = refl
  complete n (_ ∷ holes) rewrite complete (suc n) holes = refl

  numbers : List (Goal Info) → List Nat
  numbers [] = []
  numbers (goal k _ ∷ gs) = k ∷ numbers gs

  from : Nat → List Nat → List Nat
  from n [] = []
  from n (_ ∷ xs) = n ∷ from (suc n) xs

  -- Goals are numbered in source order.
  ordered : ∀ n holes → numbers (list n holes) ≡ from n holes
  ordered n [] = refl
  ordered n (_ ∷ holes) rewrite ordered (suc n) holes = refl

-- Joined displays. Each span of a part moves by the length of the text
-- before the part, so it still covers the same characters. goals_test.ml
-- checks the native join.
module Join where

  _+_ : Nat → Nat → Nat
  zero + n = n
  suc m + n = suc (m + n)

  record Span : Set where
    constructor span
    field
      first last : Nat

  shift : Nat → Span → Span
  shift o (span f l) = span (o + f) (o + l)

  width : Span → Nat
  width (span f l) = l - f
    where
      _-_ : Nat → Nat → Nat
      m - zero = m
      zero - suc n = zero
      suc m - suc n = m - n

  -- Moving a span keeps its width.
  shift-width : ∀ o s → width (shift o s) ≡ width s
  shift-width zero s = refl
  shift-width (suc o) s = shift-width o s

