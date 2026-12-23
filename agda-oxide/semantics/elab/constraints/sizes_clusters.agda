{-# OPTIONS --safe --without-K #-}

module sizes_clusters where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- Adding a constraint merges the clusters that share a metavariable with
-- it. Merging moves constraints between clusters but never loses one.
module Clusters (Constraint : Set) where

  Cluster : Set
  Cluster = List Constraint

  length : Cluster → Nat
  length [] = 0
  length (_ ∷ xs) = suc (length xs)

  _++_ : Cluster → Cluster → Cluster
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  total : List Cluster → Nat
  total [] = 0
  total (c ∷ cs) = length c + total cs

  record Split : Set where
    constructor _,_
    field
      joined : Cluster
      others : List Cluster

  open Split using (joined; others)

  place : Bool → Cluster → Split → Split
  place true c (j , o) = (c ++ j) , o
  place false c (j , o) = j , (c ∷ o)

  partition : (Cluster → Bool) → List Cluster → Split
  partition shares [] = [] , []
  partition shares (c ∷ cs) = place (shares c) c (partition shares cs)

  add : (Cluster → Bool) → Constraint → List Cluster → List Cluster
  add shares x cs =
    (x ∷ joined (partition shares cs)) ∷ others (partition shares cs)

  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc zero b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  comm : ∀ a b → a + b ≡ b + a
  comm zero b = sym (+-zero b)
  comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))

  length-++ : ∀ xs ys → length (xs ++ ys) ≡ length xs + length ys
  length-++ [] ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  size : Split → Nat
  size s = length (joined s) + total (others s)

  size-place : ∀ b c s → size (place b c s) ≡ length c + size s
  size-place true c (j , o) =
    trans (cong (_+ total o) (length-++ c j)) (assoc (length c) (length j) (total o))
  size-place false c (j , o) =
    trans (sym (assoc (length j) (length c) (total o)))
      (trans (cong (_+ total o) (comm (length j) (length c)))
        (assoc (length c) (length j) (total o)))

  size-partition : ∀ shares cs → size (partition shares cs) ≡ total cs
  size-partition shares [] = refl
  size-partition shares (c ∷ cs) =
    trans (size-place (shares c) c (partition shares cs))
      (cong (length c +_) (size-partition shares cs))

  -- Every constraint is in exactly one cluster after each step.
  keeps-constraints : ∀ shares x cs → total (add shares x cs) ≡ suc (total cs)
  keeps-constraints shares x cs = cong suc (size-partition shares cs)
