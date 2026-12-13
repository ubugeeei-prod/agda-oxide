{-# OPTIONS --safe --without-K #-}

module records where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
import Agda.Primitive as P

-- The level of the carrier is projected from the first field. A value
-- supplied at any finite level computes at that same level after packing.
module ProjectedLevel where
  record Bound : Set where
    field level : P.Level

  record Pack : P.Setω where
    field
      bound : Bound
      carrier : Set (Bound.level bound)
      inhabitant : carrier

  pack : ∀ {ℓ} (A : Set ℓ) → A → Pack
  pack {ℓ} A x =
    record { bound = record { level = ℓ } ; carrier = A ; inhabitant = x }

  unpack : (p : Pack) → Pack.carrier p
  unpack p = Pack.inhabitant p

  unpack-pack : ∀ {ℓ} (A : Set ℓ) (x : A) → unpack (pack A x) ≡ x
  unpack-pack A x = refl

module SuppliedFields where
  record Package : Set₁ where
    field
      Carrier : Set
      item : Carrier

  module Numbers (n : Nat) where
    Carrier : Set
    Carrier = Nat
    item : Carrier
    item = n

  filled : Package
  filled = record { Numbers 4 }

  overridden : Package
  overridden = record { Numbers 4 ; item = 7 }

  from-module : Package.item filled ≡ 4
  from-module = refl

  from-explicit-field : Package.item overridden ≡ 7
  from-explicit-field = refl

-- These laws elaborate over earlier fields before those fields become
-- projections. The constructors below require each written association.
record LeftComposition : Set where
  infixl 5 _∘_
  field
    _∘_ : Nat → Nat → Nat
    law : (a b c : Nat) → a ∘ b ∘ c ≡ (a ∘ b) ∘ c

record RightComposition : Set where
  infixr 8 _∘_
  field
    _∘_ : Nat → Nat → Nat
    law : (a b c : Nat) → a ∘ b ∘ c ≡ a ∘ (b ∘ c)

left-composition : LeftComposition
left-composition = record { _∘_ = _+_ ; law = λ a b c → refl }

right-composition : RightComposition
right-composition = record { _∘_ = _+_ ; law = λ a b c → refl }

-- A record is a datatype with one constructor whose fields are projected.
-- These are the laws the checker gives a record with eta, stated for the
-- dependent pair.

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

open Σ using (fst; snd)

infixr 4 _,_

-- Projections compute on the constructor.
β-fst : ∀ {A B} (a : A) (b : B a) → fst {A} {B} (a , b) ≡ a
β-fst a b = refl

β-snd : ∀ {A B} (a : A) (b : B a) → snd {A} {B} (a , b) ≡ b
β-snd a b = refl

-- Eta: every value is the constructor applied to its projections. This holds
-- definitionally, so a function matching on the constructor computes on
-- any argument.
η : ∀ {A B} (p : Σ A B) → (fst p , snd p) ≡ p
η p = refl

swap : ∀ {A B : Set} → Σ A (λ _ → B) → Σ B (λ _ → A)
swap (a , b) = b , a

-- With eta, swap reduces on a variable, and is an involution by computation.
swap-involutive : ∀ {A B : Set} (p : Σ A (λ _ → B)) → swap (swap p) ≡ p
swap-involutive p = refl

-- The type of a later field mentions earlier fields through projections.
second : ∀ {A B} (p : Σ A B) → B (fst p)
second = snd

-- Two values with equal projections are equal.
ext : ∀ {A : Set} {B : Set} (p q : Σ A (λ _ → B)) →
  fst p ≡ fst q → snd p ≡ snd q → p ≡ q
ext (a , b) (.a , .b) refl refl = refl

-- A record without fields has exactly one value up to computation.
record ⊤ : Set where
  constructor tt

unique : ∀ (x : ⊤) → x ≡ tt
unique x = refl

-- Declarations after the fields belong to the record's module. Each is a
-- function of a value of the record, in which a field stands for that
-- value's projection.
record Pair (A B : Set) : Set where
  constructor _,′_
  field
    left : A
    right : B

  flip : Pair B A
  flip = record { left = right ; right = left }

  both : Pair A A → Pair B B → Pair (Pair A A) (Pair B B)
  both as bs = record { left = as ; right = bs }

-- Seen from outside, such a declaration takes the value it is about,
flip-is : ∀ {A B : Set} (p : Pair A B) →
  Pair.flip p ≡ (Pair.right p ,′ Pair.left p)
flip-is p = refl

-- and a field in it meant the projection of that value: flipping twice
-- gives the value back, by eta.
flip-involutive : ∀ {A B : Set} (p : Pair A B) → Pair.flip (Pair.flip p) ≡ p
flip-involutive p = refl

-- A field that a record expression leaves out is found when the fields that
-- are given determine it.
record Pointed : Set₁ where
  field
    Carrier : Set
    point : Carrier

unit-pointed : Pointed
unit-pointed = record { point = tt }

carrier-found : Pointed.Carrier unit-pointed ≡ ⊤
carrier-found = refl

-- Records without eta, and irrelevant fields, are covered by the executable
-- cases.

module IrrelevantHiddenFields where
  open import Agda.Builtin.Bool using (Bool; true; false)

  record Options : Set where
    constructor options
    field
      .{hint} : Nat
      .{{evidence}} : Bool
      value : Nat

  projected : Options.value (options {1} {{false}} 7) ≡ 7
  projected = refl

  irrelevant : options {0} {{true}} 7 ≡ options {9} {{false}} 7
  irrelevant = refl

-- Applying a module copies a record's fields as functions that take the
-- module's arguments and then the record value. A postfix projection with
-- such a copy is that function applied to the value.
module AppliedFieldProjections where
  module Keyed (A : Set) where
    record Entry (B : Set) : Set where
      constructor entry
      field
        key : A
        value : B
    open Entry public using (key; value)

  open Keyed Nat using (Entry; entry; key; value)

  total : Entry Nat → Nat
  total e = e .key + e .value

  _ : total (entry 3 4) ≡ 7
  _ = refl

  -- The copy also projects in a type, here the index of a datatype.
  data Indexed : Nat → Set where
    at : (e : Entry Nat) → Indexed (e .key)

  _ : Indexed 5
  _ = at (entry 5 0)

  variable
    height : Nat

  data Tree (B : Set) : Nat → Set where
    leaf : Tree B 0
    node : Entry B → Tree B height → Tree B (suc height)

  ∃ : ∀ {B : Set} → (B → Set) → Set
  ∃ = Σ _

  -- The witness determines the parameter of Entry after matching the tree.
  root : Tree Nat (suc height) → ∃ λ e → e .key ≡ e .key
  root (node e t) = e , refl

  _ : fst (root (node (entry 3 4) leaf)) ≡ entry 3 4
  _ = refl
