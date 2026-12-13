{-# OPTIONS --safe --without-K #-}

module copatterns where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- Splitting the tree first exposes a pair in the result. Each second
-- field takes a further argument and the fork clause recurses.
module ComputedFamily where
  data Tree : Set where
    tip : ℕ → Tree
    fork : Tree → Tree

  P : Tree → Set
  P (tip n) = Σ ℕ (λ _ → ℕ → ℕ)
  P (fork t) = Σ ℕ (λ _ → ℕ → P t)

  raise : (t : Tree) → P t → P t
  raise (tip n) (k , h) .fst = k
  raise (tip n) (_ , h) .snd m = h m
  raise (fork t) (k , h) .fst = k
  raise (fork t) (_ , h) .snd m = raise t (h m)

  first : ∀ t k h → fst (raise (fork t) (k , h)) ≡ k
  first t k h = refl

  step : ∀ t k h m → snd (raise (fork t) (k , h)) m ≡ raise t (h m)
  step t k h m = refl

  leaf : ∀ n k h m → snd (raise (tip n) (k , h)) m ≡ h m
  leaf n k h m = refl

module OperatorPattern where
  data Choice : Set where
    [_] : ℕ → Choice
    none : Choice

  pair : ℕ → Choice → Σ ℕ (λ _ → ℕ)
  fst (pair n [ x ]) = x
  snd (pair n [ x ]) = n
  pair n none = n , n

  point : ∀ n x → pair n [ x ] ≡ (x , n)
  point n x = refl

  other : ∀ n → pair n none ≡ (n , n)
  other n = refl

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

module FieldBoundaries where
  record Stream : Set where
    coinductive
    constructor cons
    field
      hd : ℕ
      tl : Stream
  open Stream using (hd; tl)

  -- Check both observations of the constructor endpoint. The tail
  -- remains a whole stream and no equality of streams by eta is used.
  head-boundary : ∀ s → hd (cons (hd s) (tl s)) ≡ hd s
  head-boundary s = refl

  tail-boundary : ∀ s → tl (cons (hd s) (tl s)) ≡ tl s
  tail-boundary s = refl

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

-- Splitting the clauses. A clause is represented by the field it defines,
-- one of two here; the clauses of a field are those that carry it, in order.

same : Bool → Bool → Bool
same true true = true
same false false = true
same true false = false
same false true = false

part : Bool → List Bool → List Bool
part f [] = []
part f (c ∷ cs) with same f c
... | true = c ∷ part f cs
... | false = part f cs

length : List Bool → ℕ
length [] = 0
length (c ∷ cs) = suc (length cs)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

-- Every clause goes to exactly one field: none is dropped, none is used twice.
partition : ∀ cs → length (part false cs) + length (part true cs) ≡ length cs
partition [] = refl
partition (true ∷ cs)
  rewrite +-suc (length (part false cs)) (length (part true cs))
        | partition cs = refl
partition (false ∷ cs) rewrite partition cs = refl

-- A part holds only clauses of its own field.
data All (f : Bool) : List Bool → Set where
  [] : All f []
  _∷_ : ∀ {cs} → same f f ≡ true → All f cs → All f (f ∷ cs)

same-refl : ∀ f → same f f ≡ true
same-refl true = refl
same-refl false = refl

part-own : ∀ f cs → All f (part f cs)
part-own f [] = []
part-own true (true ∷ cs) = refl ∷ part-own true cs
part-own true (false ∷ cs) = part-own true cs
part-own false (true ∷ cs) = part-own false cs
part-own false (false ∷ cs) = refl ∷ part-own false cs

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
