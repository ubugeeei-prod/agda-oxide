{-# OPTIONS --safe --without-K #-}

module binders where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_+_) renaming (Nat to ℕ)

-- A binder ((a , b) : Σ A B) binds one variable p and lets a and b stand for
-- fst p and snd p in what follows. This is sound because a record with
-- eta-equality is its constructor applied to its projections: the pattern
-- matches every value and names nothing but its parts.

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Every value is the pair of its projections.
η : ∀ {A : Set} {B : A → Set} (p : Σ A B) → p ≡ (fst p , snd p)
η p = refl

-- A function of a pattern binder: what is written with the names,
named : ∀ {A : Set} {B : A → Set} (C : (a : A) → B a → Set) →
        ((a : A) (b : B a) → C a b) → Set
named {A} {B} C f = (p : Σ A B) → C (fst p) (snd p)

-- and its meaning, the body with the projections put for the names.
bind : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
       (f : (a : A) (b : B a) → C a b) → named C f
bind f p = f (fst p) (snd p)

-- On a pair the names are the components, so the binder behaves as the
-- pattern reads.
bind-pair : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
            (f : (a : A) (b : B a) → C a b) (a : A) (b : B a) →
            bind {C = C} f (a , b) ≡ f a b
bind-pair f a b = refl

-- Nothing about the value is lost: the names determine it.
unbind : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set} →
         ((p : Σ A B) → C (fst p) (snd p)) → (a : A) (b : B a) → C a b
unbind g a b = g (a , b)

unbind-bind : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
              (f : (a : A) (b : B a) → C a b) (a : A) (b : B a) →
              unbind {C = C} (bind {C = C} f) a b ≡ f a b
unbind-bind f a b = refl

bind-unbind : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
              (g : (p : Σ A B) → C (fst p) (snd p)) (p : Σ A B) →
              bind {C = C} (unbind {C = C} g) p ≡ g p
bind-unbind g p = refl

-- Patterns nest: the names of an inner pattern are projections of a
-- projection.
nested : ∀ {A B C : Set} (p : Σ A (λ _ → Σ B (λ _ → C))) →
         p ≡ (fst p , (fst (snd p) , snd (snd p)))
nested p = refl

-- An alias names the scrutinee while the subpattern names its parts.
module NamedParts (whole@(a , tail@(b , c)) : Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ))) where
  alias : tail ≡ snd whole
  alias = refl

  rebuild : whole ≡ (a , (b , c))
  rebuild = refl

-- Each let pattern can use the names bound by the preceding pattern.
sum-three : Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ)) → ℕ
sum-three p = let a , rest = p
                  b , c    = rest
              in a + b + c

sum-three-example : sum-three (1 , (2 , 3)) ≡ 6
sum-three-example = refl

-- A synonym exposes the same dependent field as two projections.
infixr 3 _∙_
pattern _∙_ x y = x , y

middle : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
         (p : Σ A (λ a → Σ (B a) (C a))) → B (fst p)
middle p = let (_ ∙ rest) = p
               (b ∙ _) = rest
           in b

middle-projection : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
                    (p : Σ A (λ a → Σ (B a) (C a))) →
                    middle {B = B} {C = C} p ≡ fst (snd p)
middle-projection p = refl

record Bag : Set where
  constructor bag
  field contents : ℕ

-- The record constructor fixes the domain of the unannotated binder.
inferred : ℕ
inferred = let extract = λ (bag n) → n + 1
           in extract (bag 4)

inferred-value : inferred ≡ 5
inferred-value = refl

-- A lambda pattern can pass irrelevant evidence into a new constructor.
-- Its observable result depends only on the relevant payload.
module LambdaEvidence where
  record Item : Set where
    constructor item
    field
      payload : ℕ
      .evidence : ℕ

  advance : Item → Item
  advance = λ (item n proof) → item (n + 1) proof

  advance-payload : (p : Item) → Item.payload (advance p) ≡ Item.payload p + 1
  advance-payload p = refl

  independent : (n p q : ℕ) → advance (item n p) ≡ advance (item n q)
  independent n p q = refl

-- Pattern permission is independent of definitional eta. A dependent
-- field can be projected on a neutral receiver. Rebuilding the receiver
-- requires a separate proof by cases.
module Matchable where
  record Entry (A : Set) (B : A → Set) : Set where
    no-eta-equality
    pattern
    constructor entry
    field
      key : A
      value : B key

  read : ∀ {A : Set} {B : A → Set} (p : Entry A B) → B (Entry.key p)
  read = λ (entry k v) → v

  projection : ∀ {A : Set} {B : A → Set} (p : Entry A B) →
               read p ≡ Entry.value p
  projection p = refl

  reconstruct : ∀ {A : Set} {B : A → Set} (p : Entry A B) →
                entry (Entry.key p) (read p) ≡ p
  reconstruct (entry k v) = refl

  record StreamStep (A : Set) : Set where
    inductive
    no-eta-equality
    pattern
    constructor step
    field
      head : A
      tail : StreamStep A

  next : ∀ {A} → StreamStep A → StreamStep A
  next = λ (step _ rest) → rest

  next-projects : ∀ {A} (s : StreamStep A) → next s ≡ StreamStep.tail s
  next-projects s = refl
