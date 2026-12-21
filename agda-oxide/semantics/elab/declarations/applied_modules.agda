{-# OPTIONS --safe --without-K #-}

module applied_modules where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A module with parameters is a family of definitions that each take the
-- parameters first. Applying the module gives every definition a new name
-- for itself applied to the arguments.

module M (A : Set) (x : A) where
  id : A → A
  id y = y

  it : A
  it = x

  twice : A
  twice = id it

-- From outside, a definition takes the parameters as arguments.
outside : M.it ℕ 3 ≡ 3
outside = refl

-- An applied module's names are those definitions at the arguments,
module N = M ℕ 3

applied-it : N.it ≡ M.it ℕ 3
applied-it = refl

applied-twice : N.twice ≡ M.twice ℕ 3
applied-twice = refl

-- and so are the names that opening it brings into scope.
open M Bool true using (it)

opened : it ≡ true
opened = refl

-- With some parameters left, the new names still take them.
module Half = M ℕ

half : ∀ n → Half.it n ≡ n
half n = refl

-- A constructor module inherits the surrounding section parameters.
-- Applying them in two steps leaves the datatype parameter polymorphic.
module Outer (A B : Set) where
  data Triple (C : Set) : Set where
    pack : A → B → C → Triple C

module First = Outer.Triple Bool
module Both = First ℕ

specialized-constructor : ∀ {C : Set} (b : Bool) (n : ℕ) (c : C) →
  Both.pack b n c ≡ Outer.pack b n c
specialized-constructor b n c = refl

module Inferred {x} = M ℕ x

inferred-argument : Inferred.it {x = 4} ≡ 4
inferred-argument = refl

-- A closed mixfix application takes one slot. Later arguments and the
-- alias telescope keep their positions when the member is copied.
module ClosedArguments where
  [_] : ℕ → ℕ
  [ n ] = suc n

  module Add {start : ℕ} (x y : ℕ) where
    result = start + (x + y)

  module Applied (m n : ℕ) = Add {start = 1} [ m ] [ [ n ] ]

  copied : (m n : ℕ) → Applied.result m n ≡ 1 + (suc m + suc (suc n))
  copied m n = refl

-- A record's module takes a value of the record: opening it for a value
-- names that value's fields.
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

  swapped : Pair B A
  swapped = record { fst = snd ; snd = fst }

module _ (p : Pair ℕ Bool) where
  open Pair p using (fst; snd; swapped)

  fields : (fst , snd) ≡ p
  fields = refl

  declared : swapped ≡ (snd , fst)
  declared = refl

-- A record application also fixes the receiver in the nested module's
-- parameter type. The remaining argument may depend on its field.
record Family : Set₁ where
  field A : Set
  module Fiber (x : A) where
    value : A
    value = x

module FiberLaw (f : Family) (x : Family.A f) where
  module Applied = Family f
  module At = Applied.Fiber x

  specialize : At.value ≡ x
  specialize = refl

-- A variable reexported through a module application keeps its
-- declaring field type, even after the field goes out of scope.
module FieldVariable (f : Family) where
  open Family f using (A)
  variable
    point : A

module ThroughFamily (f : Family) where
  open FieldVariable f public using (point)

module NaturalPoints where
  open ThroughFamily (record { A = ℕ }) using (point)

  witness : point ≡ point
  witness = refl

  at-zero : witness {point = zero} ≡ refl
  at-zero = refl

-- How many arguments a name still takes for the modules it is seen
-- through. Leaving a module adds its parameters; applying the module to n
-- arguments takes n away, and may not take more than there are.

leave : ℕ → ℕ → ℕ
leave parameters wanted = wanted + parameters

_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

apply : ℕ → ℕ → ℕ
apply supplied wanted = wanted ∸ supplied

+-zero : ∀ m → m + 0 ≡ m
+-zero zero = refl
+-zero (suc m) rewrite +-zero m = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

+-∸ : ∀ m n → (m + n) ∸ n ≡ m
+-∸ m zero = +-zero m
+-∸ m (suc n) rewrite +-suc m n = +-∸ m n

-- Applying a module to all of its parameters gives names that take what
-- they took inside it.
apply-leave : ∀ parameters wanted →
  apply parameters (leave parameters wanted) ≡ wanted
apply-leave parameters wanted = +-∸ wanted parameters

-- A re-export can capture the enclosing module's arguments while still
-- asking callers for the parameters of the module it re-exports.
module Enclosing (base : ℕ) where
  module Source (n : ℕ) where
    total : ℕ
    total = base + n
  module Reexport (k : ℕ) where
    open Source public using (total)
    local : ℕ
    local = base + k

module Reexported = Enclosing.Reexport 4 5

reexport-total : Reexported.total 6 ≡ 10
reexport-total = refl

reexport-local : Reexported.local ≡ 9
reexport-local = refl

-- A sibling submodule does not bind the exporter's parameter.
module Sibling where
  module At (n : ℕ) where
    value : ℕ
    value = n

module Exporter (m : ℕ) where
  open Sibling public using (module At)
  own : ℕ
  own = m

module Via = Exporter 1
module Selected = Via.At 2

independent : Selected.value ≡ 2
independent = refl
