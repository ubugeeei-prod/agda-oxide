{-# OPTIONS --safe --without-K #-}

module metas where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import metas_creation using (module InferredLargeDomains; module IrrelevantEvidence) public
open import metas_records
  using (Unit; unit; unit-unique; units-unique; expand; unit-function; unit-function-β) public
open import metas_solutions using (module PathAssignment; _×_; _,_; module _×_) public

-- Expanding both hidden records preserves the type of a local map
-- together with its obligation on the dependent fields.
module ProjectedMap where
  record Package : Set₁ where
    constructor pack
    field
      Carrier : Set
      point : Carrier

  rebuild : Package → Package
  rebuild p = pack (Package.Carrier p) (Package.point p)

  pointed-map : Package → Package → Set
  pointed-map p q =
    Σ (Package.Carrier p → Package.Carrier q)
      (λ f → f (Package.point p) ≡ Package.point q)

  expand-map : (p q : Package)
             → pointed-map p q ≡ pointed-map (rebuild p) (rebuild q)
  expand-map p q = refl

  rebuild-η : (p : Package) → rebuild p ≡ p
  rebuild-η p = refl

  -- The endpoint comparison may depend on both fields of both
  -- packages. Its evidence is still required after eta expansion.
  check-endpoints : ∀ {ℓ} (check : Package → Package → Set ℓ)
                  → (p q : Package)
                  → check (rebuild p) (rebuild q) → check p q
  check-endpoints check p q evidence = evidence

module NominalEnum where
  data Kind : Set where first second : Kind
  data Flag : Set where on off : Flag

  data Selected : Set where selected : Selected
  data Unselected : Set where unselected : Unselected

  Pick : Flag → Set
  Pick on = Selected
  Pick off = Unselected

  data Front (A : Set) : Set where front : Front A
  data Back (A : Set) : Set where back : Back A

  Shape : Kind → Set → Set
  Shape first A = Front A
  Shape second A = Back A

  make : {k : Kind} {f : Flag} → Shape k (Pick f)
  make {first} = front
  make {second} = back

  inferred-front : Front Selected
  inferred-front = make

  inferred-back : Back Unselected
  inferred-back = make

  known-front : inferred-front ≡ make {first} {on}
  known-front = refl

  known-back : inferred-back ≡ make {second} {off}
  known-back = refl

module ZeroIndex where
  data Fin : ℕ → Set where
    fzero : ∀ {n} → Fin (suc n)
    fsuc : ∀ {n} → Fin n → Fin (suc n)

  rank : ∀ {n} → Fin n → ℕ
  rank fzero = zero
  rank (fsuc i) = suc (rank i)

  infer-index : ∀ n → (∀ {i j : Fin (suc n)} → rank i ≡ rank j → ℕ) → ℕ
  infer-index n prove = prove {fzero} refl

  inferred-zero : infer-index 4 (λ {i} {j} _ → rank j) ≡ 0
  inferred-zero = refl

module ConstantFamily where
  Pair : Set
  Pair = Σ ℕ (λ _ → ℕ)

  uncurry : {C : Pair → Set} → ((x y : ℕ) → C (x , y)) → (p : Pair) → C p
  uncurry f (x , y) = f x y

  -- The result family can be Nat for every pair.
  pair-sum : (x y : ℕ) → uncurry _+_ (x , y) ≡ x + y
  pair-sum x y = refl

module RecursiveResult where
  data Index : ℕ → Set where
    first : ∀ {n} → Index (suc n)
    next : ∀ {n} → Index n → Index (suc n)

  rank : ∀ {n} → Index n → ℕ
  rank first = zero
  rank (next i) = suc (rank i)

  embed : ∀ {n} {i : Index (suc n)} → Index (rank i) → Index n
  embed {n = suc n} {i = next i} first = first
  embed {n = suc n} {i = next i} (next j) = next (embed j)

  embed-next : ∀ {n} (i : Index n) → Index (suc (rank i)) → Index n
  embed-next i j = embed j

  reduction : embed-next (next (first {n = zero})) first ≡ first
  reduction = refl

-- A function type (x : A) → B lives in the least universe above those of A
-- and B. When an implicit argument is solved, the universe of its solution
-- must fit the universe its position demands; these are the order facts used.

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infixl 6 _⊔_

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- The sort of a function type is above the sort of its domain …
domain≤ : ∀ m n → m ≤ m ⊔ n
domain≤ zero n = z≤n
domain≤ (suc m) zero = ≤-refl (suc m)
domain≤ (suc m) (suc n) = s≤s (domain≤ m n)

-- … and above the sort of its codomain …
codomain≤ : ∀ m n → n ≤ m ⊔ n
codomain≤ zero n = ≤-refl n
codomain≤ (suc m) zero = z≤n
codomain≤ (suc m) (suc n) = s≤s (codomain≤ m n)

-- … and it is the least such sort.
⊔-least : ∀ {m n k} → m ≤ k → n ≤ k → m ⊔ n ≤ k
⊔-least z≤n q = q
⊔-least (s≤s p) z≤n = s≤s p
⊔-least (s≤s p) (s≤s q) = s≤s (⊔-least p q)

-- A level that is its own least upper bound with another is above it: the
-- test used when a constructor must fit in its datatype's universe.
⊔-absorb⇒≤ : ∀ m n → m ⊔ n ≡ n → m ≤ n
⊔-absorb⇒≤ zero n p = z≤n
⊔-absorb⇒≤ (suc m) (suc n) p = s≤s (⊔-absorb⇒≤ m n (suc-injective p))
  where
  suc-injective : ∀ {a b} → suc a ≡ suc b → a ≡ b
  suc-injective refl = refl

≤⇒⊔-absorb : ∀ {m n} → m ≤ n → m ⊔ n ≡ n
≤⇒⊔-absorb z≤n = refl
≤⇒⊔-absorb (s≤s p) rewrite ≤⇒⊔-absorb p = refl
