{-# OPTIONS --safe --without-K #-}

module declarations where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

module InstanceScope where
  read : ⦃ ℕ ⦄ → ℕ
  read ⦃ n ⦄ = n

  data Wrap : Set where
    wrap : ℕ → Wrap

  readWrap : ⦃ Wrap ⦄ → Wrap
  readWrap ⦃ w ⦄ = w

  positive : ℕ → Bool
  positive zero = false
  positive (suc _) = true

  instance
    module _ where
      plain : ℕ
      plain = zero
    first = suc plain
    module _ ⦃ n : ℕ ⦄ where instance
      second : Wrap
      second = wrap n
    value = positive read

  chooses-inner : readWrap ≡ wrap (suc zero)
  chooses-inner = refl

  chooses-earlier : value ≡ true
  chooses-earlier = refl

module GeneralizedClause where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  variable
    P : Bool → Set

  data Holds (F : Σ Bool (λ _ → Bool) → Set) : Set where
    intro : F (true , false) → Holds F

  test : P true → Holds (λ { (x , y) → P x })
  test p = intro p

  computed : (F : Bool → Set) (p : F true) → test {P = F} p ≡ intro p
  computed F p = refl

module RecursiveWhere where
  add : ℕ → ℕ → ℕ
  add k = go where go = λ where
    zero → k
    (suc n) → suc (go n)

  base : ∀ k → add k zero ≡ k
  base k = refl

  step : ∀ k n → add k (suc n) ≡ suc (add k n)
  step k n = refl

  twice : ℕ → ℕ
  twice = go where
    open import Agda.Builtin.Nat using () renaming (suc to next)
    go = λ where
      zero → zero
      (suc n) → next (next (go n))

  twice-step : ∀ n → twice (suc n) ≡ suc (suc (twice n))
  twice-step n = refl

module LocalApplication where
  apply : {A : Set} → (A → A) → A → A
  apply f x = f x

  advance : ℕ → ℕ
  advance n = apply step n
    where
    step : _
    step x = suc x

  computes : ∀ n → advance n ≡ suc n
  computes n = refl

module LambdaOperands where
  module Boxes where
    data Box : Set where
      ⌞_⌟ : ℕ → Box

  keep-first : ℕ → {extra : ℕ} → Boxes.Box → Boxes.Box → ℕ
  keep-first = λ where p {extra = n} Boxes.⌞ m ⌟ Boxes.⌞ k ⌟ → p + n + m

  separate : ∀ p n m k →
    keep-first p {extra = n} (Boxes.⌞ m ⌟) (Boxes.⌞ k ⌟) ≡ p + n + m
  separate p n m k = refl

  unbox : Boxes.Box → ℕ
  unbox = λ { Boxes.⌞ n ⌟ → n }

  unboxed : ∀ n → unbox (Boxes.⌞ n ⌟) ≡ n
  unboxed n = refl

-- An opened module application exposes two views of the same application.
-- The opening may rename a member or leave it out, while qualified paths
-- still refer to the applied module's original members.
module Input (n : ℕ) where
  value : ℕ
  value = n

  next : ℕ
  next = suc n

module Opening where
  open module Applied = Input 2 public using () renaming (value to selected)

qualified-next : Opening.Applied.next ≡ 3
qualified-next = refl

selected-value : Opening.selected ≡ Opening.Applied.value
selected-value = refl

-- The helper uses the clause's argument in the body. From outside the
-- clause the same argument becomes a parameter of the named module.
increment : ℕ → ℕ
increment n = next
  module Capture where
    next : ℕ
    next = suc n

captured-next : ∀ n → Capture.next n ≡ increment n
captured-next n = refl

-- In a mutual block every signature is declared before any body is checked.
-- A block is a list of declarations, true for a signature.

size : List Bool → ℕ
size [] = 0
size (_ ∷ ds) = suc (size ds)

signatures : List Bool → List Bool
signatures [] = []
signatures (true ∷ ds) = true ∷ signatures ds
signatures (false ∷ ds) = signatures ds

bodies : List Bool → List Bool
bodies [] = []
bodies (true ∷ ds) = bodies ds
bodies (false ∷ ds) = false ∷ bodies ds

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

-- The two phases together visit every declaration exactly once.
phases-cover : ∀ ds → size (signatures ds) + size (bodies ds) ≡ size ds
phases-cover [] = refl
phases-cover (true ∷ ds) rewrite phases-cover ds = refl
phases-cover (false ∷ ds)
  rewrite +-suc (size (signatures ds)) (size (bodies ds)) | phases-cover ds = refl

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

not : Bool → Bool
not true = false
not false = true

all : (Bool → Bool) → List Bool → Bool
all p [] = true
all p (d ∷ ds) = p d ∧ all p ds

-- The first phase sees only signatures and the second only bodies.
signatures-only : ∀ ds → all (λ d → d) (signatures ds) ≡ true
signatures-only [] = refl
signatures-only (true ∷ ds) = signatures-only ds
signatures-only (false ∷ ds) = signatures-only ds

bodies-only : ∀ ds → all not (bodies ds) ≡ true
bodies-only [] = refl
bodies-only (true ∷ ds) = bodies-only ds
bodies-only (false ∷ ds) = bodies-only ds

-- A block of signatures alone has no bodies: each one is then reported as a
-- missing definition.
_ : bodies (true ∷ true ∷ []) ≡ []
_ = refl

-- The order within each phase is the source order.
_ : bodies (true ∷ false ∷ true ∷ false ∷ []) ≡ false ∷ false ∷ []
_ = refl

-- Fixity pre-scanning, modules, and local blocks are covered by the
-- executable cases.

zero-branch : ℕ → ℕ
zero-branch zero = helper
  module ZeroBranch where
  helper : ℕ
  helper = 7
zero-branch (suc n) = ZeroBranch.helper

successor-branch : ℕ → ℕ
successor-branch zero = 0
successor-branch (suc n) = helper
  module SuccessorBranch where
  helper : ℕ
  helper = n

fixed-argument-omitted : ZeroBranch.helper ≡ 7
fixed-argument-omitted = refl

earlier-module-in-scope : zero-branch 3 ≡ 7
earlier-module-in-scope = refl

remaining-argument-exposed : SuccessorBranch.helper 5 ≡ 5
remaining-argument-exposed = refl

module LambdaCaptures where
  choose : ℕ → {x y : ℕ} → x ≡ y → ℕ
  choose ignored {x} = λ { refl → x }

  without-first-capture : ∀ {x y : ℕ} (p : x ≡ y) → choose 1 p ≡ choose 2 p
  without-first-capture p = refl

  record Box (size : ℕ) : Set where
    field entry : ℕ

  read : ℕ → (size : ℕ) → Box size → {n : ℕ} → zero ≡ n → ℕ
  read ignored size value = λ { refl → value .Box.entry }

  keep-domain : ∀ size (value : Box size) {n : ℕ} (p : zero ≡ n) →
    read 1 size value p ≡ read 2 size value p
  keep-domain size value p = refl

  data Choice (seed : ℕ) : ℕ → Set where
    marked : ℕ → Choice seed (suc seed)
    unmarked : Choice seed zero

  sum : (seed ignored : ℕ) → {n : ℕ} → Choice seed n → ℕ → ℕ → ℕ
  sum seed ignored =
    λ { (marked delta) → λ x y → seed + delta + x + y
      ; unmarked → λ x y → seed + x + y
      }

  keep-branch-scope : ∀ seed {n : ℕ} (p : Choice seed n) x y →
    sum seed 1 p x y ≡ sum seed 2 p x y
  keep-branch-scope seed p x y = refl

  marked-evaluates : sum 3 10 (marked 4) 5 6 ≡ 18
  marked-evaluates = refl

  unmarked-evaluates : sum 3 10 unmarked 5 6 ≡ 14
  unmarked-evaluates = refl

module CaptureThinning {A : Set} where
  data Selection : List A → List A → Set where
    empty : Selection [] []
    keep : ∀ {value full kept} → Selection full kept →
      Selection (value ∷ full) (value ∷ kept)
    drop : ∀ {value full kept} → Selection full kept →
      Selection (value ∷ full) kept

  data Slot (value : A) : List A → Set where
    newest : ∀ {env} → Slot value (value ∷ env)
    older : ∀ {binder env} → Slot value env → Slot value (binder ∷ env)

  original : ∀ {full kept value} → Selection full kept → Slot value kept → Slot value full
  original empty ()
  original (keep selected) newest = newest
  original (keep selected) (older slot) = older (original selected slot)
  original (drop selected) slot = older (original selected slot)

  _++_ : List A → List A → List A
  [] ++ env = env
  (binder ∷ binders) ++ env = binder ∷ (binders ++ env)

  under : ∀ {full kept} (binders : List A) → Selection full kept →
    Selection (binders ++ full) (binders ++ kept)
  under [] selected = selected
  under (_ ∷ binders) selected = keep (under binders selected)

  shift : ∀ {env value} (binders : List A) → Slot value env →
    Slot value (binders ++ env)
  shift [] slot = slot
  shift (_ ∷ binders) slot = older (shift binders slot)

  preserves-slots : ∀ {full kept value} (binders : List A)
    (selected : Selection full kept) (slot : Slot value kept) →
    original (under binders selected) (shift binders slot)
      ≡ shift binders (original selected slot)
  preserves-slots [] selected slot = refl
  preserves-slots (_ ∷ binders) selected slot
    rewrite preserves-slots binders selected slot = refl
