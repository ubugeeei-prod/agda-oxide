{-# OPTIONS --safe --without-K #-}

module patterns where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import patterns_arguments public
  using (module TrailingFields; module LiteralPatterns; module Qualified;
         first-qualified; first-qualified-β; module RecordPatterns; module ForcedHead)

-- The patterns written for a constructor are aligned with its fields. A
-- hidden field that has no pattern gets a wildcard; an explicit field must
-- have one.

data Visibility : Set where
  explicit hidden : Visibility

data Pattern : Set where
  wildcard : Pattern
  written : ℕ → Pattern

record Given : Set where
  constructor _∶_
  field
    visibility : Visibility
    shape : Pattern

size : ∀ {A : Set} → List A → ℕ
size [] = 0
size (_ ∷ xs) = suc (size xs)

cons : Pattern → Maybe (List Pattern) → Maybe (List Pattern)
cons p nothing = nothing
cons p (just ps) = just (p ∷ ps)

align : List Visibility → List Given → Maybe (List Pattern)
align [] [] = just []
align [] (_ ∷ _) = nothing
align (explicit ∷ fs) [] = nothing
align (explicit ∷ fs) ((explicit ∶ p) ∷ gs) = cons p (align fs gs)
align (explicit ∷ fs) ((hidden ∶ p) ∷ gs) = nothing
align (hidden ∷ fs) [] = cons wildcard (align fs [])
align (hidden ∷ fs) ((hidden ∶ p) ∷ gs) = cons p (align fs gs)
align (hidden ∷ fs) ((explicit ∶ p) ∷ gs) =
  cons wildcard (align fs ((explicit ∶ p) ∷ gs))

-- A successful alignment yields exactly one pattern per field.
align-size : ∀ fs gs ps → align fs gs ≡ just ps → size ps ≡ size fs
align-size [] [] .[] refl = refl
align-size (explicit ∷ fs) ((explicit ∶ p) ∷ gs) ps eq with align fs gs in rest
align-size (explicit ∷ fs) ((explicit ∶ p) ∷ gs) .(p ∷ qs) refl | just qs
  rewrite align-size fs gs qs rest = refl
align-size (hidden ∷ fs) [] ps eq with align fs [] in rest
align-size (hidden ∷ fs) [] .(wildcard ∷ qs) refl | just qs
  rewrite align-size fs [] qs rest = refl
align-size (hidden ∷ fs) ((hidden ∶ p) ∷ gs) ps eq with align fs gs in rest
align-size (hidden ∷ fs) ((hidden ∶ p) ∷ gs) .(p ∷ qs) refl | just qs
  rewrite align-size fs gs qs rest = refl
align-size (hidden ∷ fs) ((explicit ∶ p) ∷ gs) ps eq
  with align fs ((explicit ∶ p) ∷ gs) in rest
align-size (hidden ∷ fs) ((explicit ∶ p) ∷ gs) .(wildcard ∷ qs) refl | just qs
  rewrite align-size fs ((explicit ∶ p) ∷ gs) qs rest = refl

-- A constructor with only hidden fields needs no pattern at all.
_ : align (hidden ∷ hidden ∷ []) [] ≡ just (wildcard ∷ wildcard ∷ [])
_ = refl

-- Too many patterns, and a missing explicit one, are errors.
_ : align [] ((explicit ∶ wildcard) ∷ []) ≡ nothing
_ = refl

_ : align (explicit ∷ []) [] ≡ nothing
_ = refl

-- Named hidden patterns, which may skip earlier hidden fields, and the
-- grouping of with-clauses are covered by the executable cases.

-- Only constructors and pattern synonyms are operators in a pattern. A part
-- of any other operator in scope, such as [↭] of the type former [_↭_],
-- names a variable there, in a with binding and in a let binding alike.
module OperatorPartVariables where
  open import Agda.Builtin.Nat using (_+_)
  open import Agda.Builtin.Sigma using (Σ)

  data _↭_ : ℕ → ℕ → Set where
    same : ∀ {n} → n ↭ n

  pair : ℕ → Σ ℕ (λ _ → ℕ)
  pair n = n , suc n

  with-bound : ℕ → ℕ
  with-bound n with a , ↭ ← pair n = a + ↭

  let-bound : ℕ → ℕ
  let-bound n = let a , ↭ = pair n in a + ↭

  _ : with-bound 2 ≡ 5
  _ = refl

  _ : let-bound 2 ≡ 5
  _ = refl

------------------------------------------------------------------------
-- Eliminating from Prop

-- Under --prop, any two proofs of a proposition are definitionally equal.
-- A match on a proof is therefore sound only if the result cannot tell
-- the proofs apart. Agda 2.8.0 allows a match on a datatype in Prop only
-- when the result type is itself in Prop, or when the match is absurd,
-- so a datatype in Prop can be eliminated into a type of data or a
-- universe only when it is empty.
--
-- The model reads a proposition as a type of canonical proofs that the
-- checker identifies. An eliminator `f : P → B` is consistent with
-- definitional irrelevance when it `Respects` that identification: it
-- sends any two proofs to equal results. `into-irrelevant` and
-- `from-empty` prove that both cases Agda allows always respect it.
-- `TwoProofs` and `RelevantField` show that it fails otherwise: a large
-- elimination from a proposition with two constructors identifies ⊤ with
-- ⊥, and a proposition with a field of ℕ would identify 0 with 1.
--
-- The model does not cover definitional irrelevance in conversion,
-- sorts and universe levels, records in Prop, or matches on indices. It is a
-- specification proof about the model; agx refuses --prop at this commit,
-- so there is no implementation to compare.
module PropElimination where
  data ⊥ : Set where

  record ⊤ : Set where
    constructor tt

  Irrelevant : Set → Set
  Irrelevant B = (x y : B) → x ≡ y

  Respects : {P : Set} {ℓ : _} {B : Set ℓ} → (P → B) → Set ℓ
  Respects {P} f = (x y : P) → f x ≡ f y

  -- Into a proposition, any match respects irrelevance.
  into-irrelevant : {P B : Set} → Irrelevant B → (f : P → B) → Respects f
  into-irrelevant irrelevant f x y = irrelevant (f x) (f y)

  -- From an empty proposition, any elimination does, even into Set.
  from-empty : {P : Set} → (P → ⊥) → {ℓ : _} {B : Set ℓ} → (f : P → B) → Respects f
  from-empty empty f x y with empty x
  ... | ()

  -- Two constructors: deciding which one was used is a large elimination
  -- that cannot respect irrelevance.
  module TwoProofs where
    data Two : Set where
      left right : Two

    which : Two → Set
    which left = ⊤
    which right = ⊥

    transport : {A B : Set} → A ≡ B → A → B
    transport refl a = a

    inconsistent : Respects which → ⊥
    inconsistent respects = transport (respects left right) tt

  -- One constructor with a field of ℕ: projecting the field is an
  -- elimination into ℕ that cannot respect irrelevance.
  module RelevantField where
    data Boxed : Set where
      box : ℕ → Boxed

    unbox : Boxed → ℕ
    unbox (box n) = n

    zero≢one : zero ≡ suc zero → ⊥
    zero≢one ()

    inconsistent : Respects unbox → ⊥
    inconsistent respects = zero≢one (respects (box zero) (box (suc zero)))
