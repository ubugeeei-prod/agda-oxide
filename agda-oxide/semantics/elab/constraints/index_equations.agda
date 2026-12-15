{-# OPTIONS --safe --without-K #-}

module index_equations where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data ⊥ : Set where

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

-- Eta expansion introduces no new information about the two families.
eta-index : (F G : ℕ → ℕ → Set) →
            (λ x y → F x y) ≡ (λ x y → G x y) → F 0 1 ≡ G 0 1
eta-index F G refl = refl

eta-index-β : eta-index (λ _ _ → ℕ) (λ _ _ → ℕ) refl ≡ refl
eta-index-β = refl

transport-field : ∀ {A : Set} (B : A → Set) {x y} → x ≡ y → B x → B y
transport-field B refl value = value

module PairEquality {A : Set} {B : A → Set} {p@(x , u) q@(y , v) : Σ A B} where
  from-fields : Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v) → p ≡ q
  from-fields (refl , refl) = refl

  to-fields : p ≡ q → Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v)
  to-fields refl = refl , refl

  rebuild : (eq : p ≡ q) → from-fields (to-fields eq) ≡ eq
  rebuild refl = refl

  recover : (fields : Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v)) →
            to-fields (from-fields fields) ≡ fields
  recover (refl , refl) = refl

-- The two second fields can live in different families. Refinement at
-- the first projection transports the right payload in its own family.
module Compare {I : Set} (A B : I → Set)
               ((x , u) : Σ I A) ((y , v) : Σ I B) where
  align : x ≡ y → B y → B x
  align refl w = w

  keep : x ≡ y → B x
  keep refl = v

keeps-right : {I : Set} (A B : I → Set) (x : I) (u : A x) (v : B x) →
              Compare.keep A B (x , u) (x , v) refl ≡ v
keeps-right A B x u v = refl

-- Solving for the point of a nested eta pair preserves its carrier
-- and transports the payload in the outer record.
module NestedPoint where
  record Pointed : Set₁ where
    constructor pt
    field Carrier : Set
          point : Carrier
  open Pointed using (Carrier; point)

  record Bundle (P : Pointed → Set) : Set₁ where
    constructor box
    field base : Pointed
          tag : P base
  open Bundle using (base; tag)

  keep : {P : Pointed → Set} (n : Bundle P) (f : ℕ → Carrier (base n)) (x : ℕ) →
         point (base n) ≡ f x → P (pt (Carrier (base n)) (f x))
  keep n f x refl = tag n

  keep-β : {P : Pointed → Set} {A : Set} (f : ℕ → A) (x : ℕ) (v : P (pt A (f x))) →
           keep {P} (box (pt A (f x)) v) f x refl ≡ v
  keep-β f x v = refl

-- Refining the first field against a constructor transports the payload
-- to its selected type. The computation rule preserves the value.
module Selected where
  record Choice (P : Bool → Set) : Set where
    constructor choose
    field
      tag : Bool
      payload : P tag
  open Choice using (tag; payload)

  keep : ∀ {P} (d : Choice P) → tag d ≡ true → P true
  keep d refl = d .payload

  keep-β : ∀ {P : Bool → Set} (x : P true) → keep (choose {P} true x) refl ≡ x
  keep-β x = refl

-- A second projection can select a new tag without changing the
-- payload. In the branch its type is indexed by the selected tag.
module NestedField where
  open Selected using (Choice; choose)
  open Choice using (tag; payload)

  record Bundle (P : Bool → Set) : Set where
    constructor bundle
    field target : Choice P
  open Bundle using (target)

  keep : ∀ {P} (b : Bundle P) (d : Choice P) →
         tag d ≡ tag (target b) → P (tag (target b))
  keep b d refl = payload d

  keep-β : ∀ {P : Bool → Set} (i : Bool) (x y : P i) →
           keep (bundle {P} (choose i x)) (choose i y) refl ≡ y
  keep-β i x y = refl

-- Matching on a value of an indexed family unifies the family's indices with
-- those of each constructor. The unifier uses four rules; these are the facts
-- about constructors that justify them, stated for ℕ.

-- Injectivity: c x = c y reduces to x = y.
injectivity : ∀ {m n} → suc m ≡ suc n → m ≡ n
injectivity refl = refl

-- Conflict: distinct constructors are never equal, so the case is impossible.
conflict : ∀ {n} → ¬ (zero ≡ suc n)
conflict ()

conflict′ : ∀ {n} → ¬ (suc n ≡ zero)
conflict′ ()

-- Cycle: a value is never a proper part of itself, so the case is impossible.
cycle : ∀ n → ¬ (n ≡ suc n)
cycle zero ()
cycle (suc n) p = cycle n (injectivity p)

cycle₂ : ∀ n → ¬ (n ≡ suc (suc n))
cycle₂ zero ()
cycle₂ (suc n) p = cycle₂ n (injectivity p)

-- Solution: an equation x = t with x a variable is eliminated by replacing x.
-- Anything that holds of t holds of x.
solution : ∀ (P : ℕ → Set) {x t} → x ≡ t → P t → P x
solution P refl p = p

solution′ : ∀ (P : ℕ → Set) {x t} → t ≡ x → P t → P x
solution′ P refl p = p

-- Injectivity repeats through nested constructors.
injectivity₂ : ∀ {m n} → suc (suc m) ≡ suc (suc n) → m ≡ n
injectivity₂ p = injectivity (injectivity p)

-- The indices of these values already fix both arguments preceding the
-- evidence. Matching their equality determines the evidence, without any
-- reflexive equation on the fixed arguments.
infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

evidence-injectivity : ∀ {m n} {p q : m ≤ n} → s≤s p ≡ s≤s q → p ≡ q
evidence-injectivity refl = refl

-- The length of a cons cell is fixed by the type of its tail, so the
-- indices of here fix n twice without making n a repeated index.
data Vec (A : Set) : ℕ → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

data Any {A : Set} (P : A → Set) : ∀ {n} → Vec A n → Set where
  here : ∀ {n x} {xs : Vec A n} → P x → Any P (x ∷ xs)

here-injective : ∀ {A : Set} {P : A → Set} {n x} {xs : Vec A n} {p q : P x} →
                 here {P = P} {xs = xs} p ≡ here q → p ≡ q
here-injective refl = refl
