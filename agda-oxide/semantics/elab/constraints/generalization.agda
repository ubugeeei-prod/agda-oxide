{-# OPTIONS --safe --without-K #-}

module generalization where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

open import generalized_dependencies public
  using (module EndpointLevel; module Inherited; module IndexedRelation)

-- What the rule means for a signature. The variables that the type of a
-- variable mentions are that variable's own: A and B below each have a
-- level, so conv applies at two universes at once.
variable
  a : Level
  A B : Set a

conv : (A → B) → A → B
conv f x = f x

two-universes : (Set → ℕ) → Set → ℕ
two-universes = conv

-- The arguments stand in the order the variables are first needed, each
-- after the variables its type mentions.
in-order : (Set → ℕ) → Set → ℕ
in-order = conv {lsuc lzero} {Set} {lzero} {ℕ}

-- A generalizable record is one argument even when several of its fields
-- are ordinary types that could separately have been generalized.
module Records where
  record PairOfTypes : Set₁ where
    field
      left right : Set

  variable
    R : PairOfTypes

  module _ (r : PairOfTypes) where
    record Box : Set where
      field value : PairOfTypes.left r

  get : Box R → PairOfTypes.left R
  get = Box.value

  example : PairOfTypes
  example = record { left = ℕ ; right = Bool }

  gets-value : get {R = example} (record { value = 7 }) ≡ 7
  gets-value = refl

module RetryIndex where
  data At : ℕ → Set where
    here : (n : ℕ) → At (suc n)

  position : ∀ {n} → At n → ℕ
  position (here n) = n

  lower : ∀ {n} (i : At (suc n)) → n ≡ position i → ℕ
  lower (here n) _ = n

  variable
    n : ℕ
    i j : At n

  -- The proofs determine the index after the occurrences of i and j in
  -- lower. The two indices therefore use suc n with no new argument.
  known : ∀ {p : n ≡ position i} {q : n ≡ position j} →
          lower i p ≡ lower j q → n ≡ position i
  known {n} {i} {j} {p} {q} _ = p

  sample : known {2} {here 2} {here 2} {refl} {refl} refl ≡ refl
  sample = refl

module CapturedValues where
  data Tagged (T : Set a) : Set a where
    tag : T → ℕ → Tagged T

  observe : Tagged A → ℕ
  observe (tag _ n) = n

  inferred : (x : Tagged A) → let n = observe x in suc n ≡ suc (observe x)
  inferred x = refl

  annotated : (x : Tagged A) →
    let n : ℕ
        n = observe x
    in suc n ≡ suc (observe x)
  annotated x = refl

  record Pair : Set where
    constructor pair
    field first second : ℕ

  both : Tagged A → Pair
  both x = pair (observe x) zero

  projected : (x : Tagged A) →
    let (pair n _) = both x in suc n ≡ suc (observe x)
  projected x = refl
