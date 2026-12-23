{-# OPTIONS --safe --without-K #-}

module index_fields where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A constructor can carry the path that determines an earlier index.
-- The occurrence of refl in the nested witness determines y by path induction.
module DependentWitness where
  data At {A : Set} (x : A) : A → Set where
    at : ∀ {y} → x ≡ y → At x y

  data Mark {A : Set} {x : A} : (y : A) → At x y → A → Set where
    marked : Mark x (at refl) x

  unique : ∀ {A : Set} {x y u v : A} {witness : At x y} →
           Mark y witness u → Mark y witness v → u ≡ v
  unique marked marked = refl

-- Deletion: a reflexive equation x = x carries no information, but removing
-- it by matching is uniqueness of identity proofs. With --without-K the
-- unifier refuses; the statement below is exactly what it would assume.
Deletion : Set₁
Deletion = ∀ (A : Set) (x : A) (p : x ≡ x) → p ≡ refl

-- This file is checked with --without-K, so no proof of Deletion is given.
-- The executable cases check that such a match is rejected under the flag.

-- Unlike an arbitrary endpoint, this constructor reduces to a single
-- empty eta record. The equation telescope has no residual fields.
module EmptyRecordEndpoint where
  record One : Set where
    constructor star

  data Wrap (A : Set) : Set where
    value : A → Wrap A
    exception : One → Wrap A

  unique : ∀ {A} (p : _≡_ {A = exception {A} star ≡ exception star} refl refl) →
           p ≡ refl
  unique refl = refl

  computes : unique {ℕ} refl ≡ refl
  computes = refl

-- A constructor with no fields can still retain a path in its index.
-- Mark fixes the parameter x. At index y it has the same information
-- as x ≡ y, even when y happens to be x at the point of use.
module FixedEndpoint (A : Set) (x : A) where
  data Mark : A → Set where
    mark : Mark x

  encode : ∀ {y} → x ≡ y → Mark y
  encode refl = mark

  decode : ∀ {y} → Mark y → x ≡ y
  decode mark = refl

  recover : ∀ {y} (p : x ≡ y) → decode (encode p) ≡ p
  recover refl = refl

  recover-mark : ∀ {y} (m : Mark y) → encode (decode m) ≡ m
  recover-mark mark = refl

  ap : ∀ {B C : Set} (f : B → C) {u v} → u ≡ v → f u ≡ f v
  ap f refl = refl

  join : ∀ {B : Set} {u v w : B} → u ≡ v → v ≡ w → u ≡ w
  join refl q = q

  reverse : ∀ {B : Set} {u v : B} → u ≡ v → v ≡ u
  reverse refl = refl

  -- Keep the second endpoint p free so that path induction is legal.
  recover-loop : ∀ {p : x ≡ x} (q : refl ≡ p) →
    join (ap decode (ap encode q)) (recover p) ≡ q
  recover-loop refl = refl

  -- Deleting the empty field list as if it settled the whole equation
  -- would also settle arbitrary second loops at x (decision 0742).
  deletion-implies-loop : ((r : mark ≡ mark) → r ≡ refl) →
    (q : _≡_ {A = x ≡ x} refl refl) → q ≡ refl
  deletion-implies-loop delete q with recover-loop q
  ... | roundtrip rewrite delete (ap encode q) = reverse roundtrip

  recover-equation : ∀ {m : Mark x} (r : mark ≡ m) →
    join (ap encode (ap decode r)) (recover-mark m) ≡ r
  recover-equation refl = refl

  -- Conversely, evidence for the residual obligation suffices.
  loop-implies-deletion : ((q : _≡_ {A = x ≡ x} refl refl) → q ≡ refl) →
    (r : mark ≡ mark) → r ≡ refl
  loop-implies-deletion solve r with recover-equation r
  ... | roundtrip rewrite solve (ap decode r) = reverse roundtrip

-- At a closed constructor index, reconstruction discharges the equation.
module ClosedEndpoint where
  open FixedEndpoint ℕ 0 using (mark; deletion-implies-loop)

  delete-zero : (r : mark ≡ mark) → r ≡ refl
  delete-zero refl = refl

  second-zero : (q : _≡_ {A = (0 ≡ 0)} refl refl) → q ≡ refl
  second-zero = deletion-implies-loop delete-zero

-- The first field is determined by a constant lambda. The second
-- field remains independent, including under a local module parameter.
module ConstantField where
  record Pair : Set where
    constructor pair
    field
      f : Bool → Bool
      tag : Bool

  open Pair using (f; tag)

  module _ (p : Pair) where
    alias : Bool → Bool
    alias = f p

    recover : alias ≡ (λ _ → true) → p ≡ pair (λ _ → true) (tag p)
    recover refl = refl

  computes : (b : Bool) → recover (pair (λ _ → true) b) refl ≡ refl
  computes b = refl
