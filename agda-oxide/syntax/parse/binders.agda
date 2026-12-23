{-# OPTIONS --safe --without-K #-}

module binders where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- A shared annotation keeps the type in scope before any binder shadows it.
Number : Set
Number = ℕ

pick-hidden : (Number {x y} ⦃ instance-value ⦄ : Number) → ℕ
pick-hidden Number {x} {y} ⦃ instance-value ⦄ = x

pick-hidden-β : pick-hidden 1 {2} {3} ⦃ 4 ⦄ ≡ 2
pick-hidden-β = refl

-- Two hidden pattern aliases can share the same parameter type.
module Pairs {left@(a , b) right@(c , d) : Σ ℕ (λ _ → ℕ)} where
  endpoints : Σ ℕ (λ _ → ℕ)
  endpoints = a , d

endpoints-β : Pairs.endpoints {left = 1 , 2} {right = 3 , 4} ≡ (1 , 4)
endpoints-β = refl

-- A hidden lambda binder may take its argument apart as well.
second-hidden : ({p : Σ ℕ (λ _ → ℕ)} → ℕ) → ℕ
second-hidden k = k {1 , 2}

second-hidden-β : second-hidden (λ {(a , b)} → b) ≡ 2
second-hidden-β = refl

-- Names alone in parentheses are untyped binders of a quantifier.
const-flip : ∀ (b) {c : ℕ} → ℕ → ℕ
const-flip b _ = b

const-flip-β : const-flip 1 {2} 3 ≡ 1
const-flip-β = refl

-- λ {B = b} binds the hidden argument named B and skips the one before it.
pick-named : ({A : Set} {B : ℕ} → ℕ) → ℕ
pick-named k = k {ℕ} {7}

pick-named-β : pick-named (λ {B = b} → b) ≡ 7
pick-named-β = refl

-- λ p@(a , b) names the pair and its parts.
swap-named : Σ ℕ (λ _ → ℕ) → Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ)
swap-named = λ p@(a , b) → p , b

swap-named-β : swap-named (1 , 2) ≡ ((1 , 2) , 2)
swap-named-β = refl

-- Both relevance attributes ignore their arguments independently of quantity.
discard : @irr ℕ → (@irrelevant y : ℕ) → ℕ
discard = λ (@irr x) y → zero

discard-β : discard 1 2 ≡ zero
discard-β = refl

-- A typed group is a list of parts, each with one visibility. Every binder
-- of the group gets its part's visibility and the type of the whole group.
data Visibility : Set where
  explicit implicit instance-argument : Visibility

record Part : Set where
  constructor part
  field
    visibility : Visibility
    names : List ℕ

record Binder (Type : Set) : Set where
  constructor binder
  field
    visibility : Visibility
    name : ℕ
    type : Type

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

part-binders : {Type : Set} → Type → Visibility → List ℕ → List (Binder Type)
part-binders type visibility [] = []
part-binders type visibility (name ∷ names) =
  binder visibility name type ∷ part-binders type visibility names

group : {Type : Set} → Type → List Part → List (Binder Type)
group type [] = []
group type (part visibility names ∷ parts) =
  part-binders type visibility names ++ group type parts

part-names : List Part → List ℕ
part-names [] = []
part-names (part _ names ∷ parts) = names ++ part-names parts

binder-names : {Type : Set} → List (Binder Type) → List ℕ
binder-names [] = []
binder-names (binder _ name _ ∷ binders) = name ∷ binder-names binders

-- No name is lost or reordered.
group-names : ∀ {Type : Set} (type : Type) parts →
  binder-names (group type parts) ≡ part-names parts
group-names type [] = refl
group-names type (part visibility names ∷ parts) = go names
  where
  go : ∀ names →
    binder-names (part-binders type visibility names ++ group type parts) ≡
    (names ++ part-names parts)
  go [] = group-names type parts
  go (name ∷ names) rewrite go names = refl

-- (x {y z} w : A)
_ : group 0
      (part explicit (1 ∷ []) ∷ part implicit (2 ∷ 3 ∷ []) ∷
       part explicit (4 ∷ []) ∷ []) ≡
    binder explicit 1 0 ∷ binder implicit 2 0 ∷ binder implicit 3 0 ∷
    binder explicit 4 0 ∷ []
_ = refl
