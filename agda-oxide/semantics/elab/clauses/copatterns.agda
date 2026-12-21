{-# OPTIONS --safe --without-K #-}

module copatterns where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import copatterns_mixed_heads public
  using (module ComputedFamily; module OperatorPattern; same; part; length;
         +-suc; partition; All; []; _∷_; same-refl; part-own)
open import copatterns_path_fields public using (module FieldBoundaries)

data ⊥ : Set where

module HiddenArguments where
  record Box : Set where
    field get : ℕ
  open Box using (get)

  add : {n : ℕ} → ℕ → Box
  add whole@{suc n} x .get = whole + x
  add {zero} x .get = x

  computes : ∀ n x → get (add {n} x) ≡ n + x
  computes zero x = refl
  computes (suc n) x = refl

module NestedSibling where
  Pair : Set → Set → Set
  Pair A B = Σ A (λ _ → B)

  value : ℕ → Pair ℕ (Pair ℕ ℕ)
  value n .fst = n
  value n .snd .fst = suc n
  value n .snd .snd = value n .snd .fst

  computes : (n : ℕ) → value n ≡ (n , (suc n , suc n))
  computes n = refl

-- The law constrains the first argument even though the second
-- argument is a pair of observations. Check the result on arbitrary
-- inputs, including ones outside the law.
module LaterLaw where
  record Op : Set where
    field identity : ℕ → ℕ
  open Op using (identity)

  Pair : Set
  Pair = Σ ℕ (λ _ → ℕ)

  record Law (z : Pair) : Set where
    field
      app : Pair → Pair → ℕ
      law : (x : Pair) → app x z ≡ fst x
  open Law using (app; law)

  left : (op : Op) (s : Pair) → Law (identity op (fst s) , identity op (snd s))
  left op s .app x y = _
  left op s .law x = refl

  computes : (op : Op) (s x y : Pair) → app (left op s) x y ≡ fst x
  computes op s x y = refl


-- A function into a record is defined by giving each field of its result.
-- The implementation makes one function per field and defines the function
-- itself as the constructor applied to them.

-- For a record with eta-equality nothing is lost: a function into the record
-- is the constructor applied to its own fields,
η : ∀ {A B : Set} {C : B → Set} (f : A → Σ B C) (x : A) →
    f x ≡ (fst (f x) , snd (f x))
η f x = refl

-- and the fields of the constructed function are the functions it was made
-- from, so each clause holds as it was written.
β₁ : ∀ {A B : Set} {C : B → Set} (g : A → B) (h : (x : A) → C (g x)) (x : A) →
     fst {B = C} (g x , h x) ≡ g x
β₁ g h x = refl

β₂ : ∀ {A B : Set} {C : B → Set} (g : A → B) (h : (x : A) → C (g x)) (x : A) →
     snd {B = C} (g x , h x) ≡ h x
β₂ g h x = refl

-- Which fields a field may use. A part spans the positions of its first and
-- last clause. Upstream checks clause by clause, so a clause knows the
-- clauses before it; a part is shown to another only when it ends before the
-- other begins, and then every clause of it is before every clause of the
-- other.

infix 4 _<_ _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s p) = <-irrefl p

record Span : Set where
  constructor span
  field
    first last : ℕ
    ordered : first ≤ last

open Span using (first; last; ordered)

Shown : Span → Span → Set
Shown p q = last p < first q

-- A clause of the shown part, at a position within its span, is before every
-- clause of the other.
shown-before : ∀ p q i j → Shown p q → i ≤ last p → first q ≤ j → i < j
shown-before p q i j s i≤ ≤j = ≤-trans (s≤s i≤) (≤-trans s ≤j)

-- Two parts are never shown to each other, so no field is checked against a
-- definition that depends on it in turn.
shown-asym : ∀ p q → Shown p q → Shown q p → ⊥
shown-asym p q s t =
  <-irrefl (≤-trans s (≤-trans (ordered q) (≤-trans (≤-step t) (ordered p))))
  where
  ≤-step : ∀ {m n} → suc m ≤ n → m ≤ n
  ≤-step {zero} _ = z≤n
  ≤-step {suc m} (s≤s p) = s≤s (≤-step p)

shown-trans : ∀ p q r → Shown p q → Shown q r → Shown p r
shown-trans p q r s t = ≤-trans s (≤-trans (ordered q) (≤-step t))
  where
  ≤-step : ∀ {m n} → suc m ≤ n → m ≤ n
  ≤-step {zero} _ = z≤n
  ≤-step {suc m} (s≤s p) = s≤s (≤-step p)

-- A helper for a hidden field can inspect its input. The visible
-- helper uses only the visible input. Changing either hidden value
-- preserves every observation through the visible projection.
module FieldScope (Hidden Visible : Set) where
  record Pair : Set where
    field
      secret : Hidden
      result : Visible
  open Pair using (secret; result)

  build : (Hidden → Hidden) → Hidden → Visible → Pair
  build f x v .secret = f x
  build f x v .result = v

  retained : ∀ f x v → secret (build f x v) ≡ f x
  retained f x v = refl

  independent : ∀ f g x y v → result (build f x v) ≡ result (build g y v)
  independent f g x y v = refl

-- A lazy record can expose a completed projection even while a
-- different projection of that record is not yet defined.
module Interleaved where
  record Pair : Set where
    no-eta-equality
    field early late : ℕ
  open Pair using (early; late)

  record Certified : Set where
    field
      pair : Pair
      law : pair .early ≡ zero
  open Certified using (pair; law)

  example : Certified
  example .pair .early = zero
  example .law = refl
  example .pair .late = suc zero

  restored : example .pair .late ≡ suc zero
  restored = refl
