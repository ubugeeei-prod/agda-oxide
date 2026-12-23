{-# OPTIONS --safe --without-K #-}

module instances where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import instances_candidates using (module InstanceChoice; module InstanceExamples) public
open import instances_specificity using (module OverlapInsertion; module OverlapExamples) public

record Ready (n : ℕ) : Set where
  field
    evidence : ⊤

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = _

use : (n : ℕ) → .{{Ready n}} → ℕ
use n = n

erase-after-search : (n : ℕ) → use (suc n) ≡ use (suc n) {{ready}}
erase-after-search n = refl

-- A local witness and a visible global witness can both justify the call.
use-local : (n : ℕ) → .{{local : Ready (suc n)}} → ℕ
use-local n = use (suc n)

use-local-β : use-local 4 {{ready}} ≡ 5
use-local-β = refl

data Tagged (n : ℕ) : Set where
  tagged : Tagged n

read-tag : ∀ {n} → .{{Ready n}} → Tagged n → ℕ
read-tag {n} _ = n

read-local : ∀ n → .{{Ready n}} → ℕ
read-local n = read-tag (tagged {n})

read-local-β : read-local 3 ≡ 3
read-local-β = refl

supply : ∀ {n} → .{{Ready n}} → Tagged n
supply = tagged

shared-index : ∀ {n} → Tagged n → Tagged n → ℕ
shared-index {n} _ _ = n

-- The second argument fixes the index requested by the first one.
relay : ∀ n → .{{_ : Ready n}} → .{{_ : Ready (suc n)}} → ℕ
relay n = shared-index supply (tagged {n})

relay-β : relay 3 {{ready}} {{ready}} ≡ 3
relay-β = refl

record Witness (n : ℕ) : Set where
  field
    amount : ℕ

value : (n : ℕ) → {{Witness n}} → ℕ
value n {{proof}} = Witness.amount proof

instance
  next : {n : ℕ} → Witness (suc n)
  next {n} = record { amount = n }

recover-index : (n : ℕ) → value (suc n) ≡ n
recover-index n = refl

record Regional (n : ℕ) : Set where
  field amount : ℕ

read-regional : (n : ℕ) → {{Regional n}} → ℕ
read-regional n {{proof}} = Regional.amount proof

local-result : ℕ → ℕ
local-result n = read-regional n
  where instance
    candidate : Regional n
    candidate = record { amount = n }

local-result-β : local-result (suc 0) ≡ suc 0
local-result-β = refl

next-regional : (n : ℕ) → Regional (suc n)
next-regional n = record { amount = suc n }

anonymous-result : ℕ → ℕ
anonymous-result n = read-regional (suc n)
  where instance
    _ : Regional n
    _ = record { amount = n }
    _ = next-regional n

anonymous-result-β : anonymous-result 0 ≡ suc 0
anonymous-result-β = refl

module ExpectedResult where
  data Permit (n : ℕ) : Set where permit : Permit n
  data Box (n : ℕ) : Set where box : Box n
  data Holds (sum divisor : ℕ) : Set where witness : Holds sum divisor

  left : {m : ℕ} (n : ℕ) {d : ℕ} .{{_ : Permit d}} → Box d → Holds (m + n) d
  left n _ = witness

  module _ (commute : (m n : ℕ) → m + n ≡ n + m) where
    right : (m : ℕ) {n d : ℕ} .{{_ : Permit d}} → Box d → Holds (m + n) d
    right m {n} rewrite commute m n = left {n} m

module ConsecutiveBlocks where
  record First : Set where
    constructor first
    field first-number : ℕ

  record Second : Set where
    constructor second
    field second-number : ℕ

  combine : {{a : First}} → {{b : Second}} → ℕ
  combine {{a}} {{b}} = First.first-number a + Second.second-number b

  together : ℕ
  together = let instance _ = first 2 ; instance _ = second 5 in combine

  together-value : together ≡ 7
  together-value = refl

module Prerequisites where
  data Raw (m : ℕ) : Set where raw : Raw m
  data Derived (n : ℕ) : Set where derived : Derived n

  derive : ∀ n {m} → .{{_ : Raw m}} → Derived n
  derive n = derived

  read-derived : ∀ n → .{{_ : Derived n}} → ℕ
  read-derived n = n

  with-prerequisite : ∀ n m → .{{_ : Raw m}} → ℕ
  with-prerequisite n m = read-derived n
    where instance _ = derive n

  reads-derived : with-prerequisite 3 4 {{raw}} ≡ 3
  reads-derived = refl

-- The instance supplies the index before the next argument is checked.
module IndexedApplication where
  open import Agda.Builtin.Nat using (zero)
  open import Agda.Builtin.FromNat using (Number; fromNat)

  instance
    numbers : Number ℕ
    numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

  Family : ℕ → Set
  Family zero = ℕ
  Family (suc n) = ℕ → ℕ

  apply : (n : ℕ) → Family n
  apply zero = zero
  apply (suc n) = suc

  computes : apply 1 zero ≡ suc zero
  computes = refl

  consume-indexed : (n : ℕ) → Family n → ℕ
  consume-indexed zero x = x
  consume-indexed (suc n) f = f zero

  lambda-computes : consume-indexed 1 (λ x → x) ≡ zero
  lambda-computes = refl

  open import Agda.Builtin.Nat using (mod-helper)

  remainder : ℕ → ℕ → ℕ
  remainder x zero = 0
  remainder x (suc n) = mod-helper zero n x n

  inferred-divisor : (x n : ℕ) → remainder x _ ≡ mod-helper zero n x n
  inferred-divisor x n = refl

-- An instance determines whether its field accepts another argument.
module IndexedProjection where
  Family : Bool → Set → Set
  Family true X = X → X
  Family false X = X

  record Class (b : Bool) (F X : Set) : Set where
    field apply : F → Family b X
  open Class ⦃ ... ⦄ using (apply)

  call : {F X : Set} → ⦃ Class true F X ⦄ → F → X → X
  call f x = apply f x

  call-β : {F X : Set} → ⦃ c : Class true F X ⦄ → (f : F) (x : X) →
           call f x ≡ Class.apply c f x
  call-β _ _ = refl

  -- The final argument selects between two witnesses for the same index.
  select : {F X Y : Set} → ⦃ Class true F X ⦄ → ⦃ Class true F Y ⦄ → F → X → X
  select f x = apply f x

  select-β : {F X Y : Set} → ⦃ c : Class true F X ⦄ → ⦃ d : Class true F Y ⦄ →
             (f : F) (x : X) → select ⦃ c ⦄ ⦃ d ⦄ f x ≡ Class.apply c f x
  select-β _ _ = refl

-- A candidate may wait on its own index while the requested type is fixed.
module FixedGoal where
  data X : Set where
    x : X

  family : ℕ → Set
  family 0 = X → X
  family (suc _) = ℕ → ℕ

  record Choice (A : Set) : Set where
    field chosen : Bool
  open Choice ⦃ ... ⦄ using (chosen)

  instance
    fallback : ∀ {n} → Choice (family n)
    fallback .Choice.chosen = false
    {-# INCOHERENT fallback #-}

    exact : Choice ({_ : X} → X)
    exact .Choice.chosen = true

  selected : chosen {A = {_ : X} → X} ≡ true
  selected = refl
