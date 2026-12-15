{-# OPTIONS --safe --without-K #-}

module eval_readback where

open import eval_literals using (compare; less; equal; greater)

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)

-- Each publication is a completed read under a fixed evaluator state.
-- The hash and the order of replacement may choose a candidate but
-- cannot establish equality of its value or binder level.
module CompletedReadback {V T : Set} (read : ℕ → V → T) where
  data Lookup (n : ℕ) (v : V) : Set where
    miss : Lookup n v
    found : ∀ {m w} (term : T) → read m w ≡ term → m ≡ n → w ≡ v →
      Lookup n v

  result : ∀ {n v} → Lookup n v → T
  result {n} {v} miss = read n v
  result (found term _ _ _) = term

  correct : ∀ {n v} (entry : Lookup n v) → result entry ≡ read n v
  correct miss = refl
  correct (found _ refl refl refl) = refl

  binder-read : ∀ (lam : T → T) {n v} (entry : Lookup (suc n) v) →
    lam (result entry) ≡ lam (read (suc n) v)
  binder-read lam entry rewrite correct entry = refl

-- A branch can replace the constructor while transforming evidence
-- indexed by that constructor. The observer reads only the final tag.
module ConstructorObservation (Tag : Set) (Field : Tag → Set) where
  data Value : Set where
    pack : (t : Tag) → Field t → Value

  data Tree : Set where
    leaf : (t : Tag) → Field t → Tree
    decide : Bool → Tree → Tree → Tree
    relay : (f : Tag → Tag) → ((t : Tag) → Field t → Field (f t)) → Tree → Tree

  wrap : (f : Tag → Tag) → ((t : Tag) → Field t → Field (f t)) → Value → Value
  wrap f g (pack t x) = pack (f t) (g t x)

  full : Tree → Value
  full (leaf t x) = pack t x
  full (decide true l r) = full l
  full (decide false l r) = full r
  full (relay f g sub) = wrap f g (full sub)

  observe : Tree → Tag
  observe (leaf t _) = t
  observe (decide true l r) = observe l
  observe (decide false l r) = observe r
  observe (relay f _ sub) = f (observe sub)

  tag : Value → Tag
  tag (pack t _) = t

  mapped : ∀ f g v → tag (wrap f g v) ≡ f (tag v)
  mapped f g (pack t x) = refl

  agrees : ∀ tree → tag (full tree) ≡ observe tree
  agrees (leaf t x) = refl
  agrees (decide true l r) = agrees l
  agrees (decide false l r) = agrees r
  agrees (relay f g sub) rewrite mapped f g (full sub) | agrees sub = refl

module ConstructorReadback where
  -- A nullary constructor can take another rewrite step without arguments.
  -- Exhausting the bound has a separate result from reaching a normal form.
  read-back : (ℕ → Maybe ℕ) → ℕ → ℕ → Maybe ℕ
  read-back rules fuel constructor-id with rules constructor-id
  ... | nothing = just constructor-id
  ... | just target with fuel
  ...   | zero = nothing
  ...   | suc remaining = read-back rules remaining target

  leaf : ∀ rules fuel constructor-id → rules constructor-id ≡ nothing →
    read-back rules fuel constructor-id ≡ just constructor-id
  leaf rules fuel constructor-id miss rewrite miss = refl

  cycle : ∀ rules fuel constructor-id → rules constructor-id ≡ just constructor-id →
    read-back rules fuel constructor-id ≡ nothing
  cycle rules zero constructor-id self rewrite self = refl
  cycle rules (suc remaining) constructor-id self rewrite self =
    cycle rules remaining constructor-id self

-- After checking the current tree and constructor, a Boolean family exposes
-- two global leaves. The proposal can be any global number. A mismatch
-- takes the ordinary branch, which charges the same single body step.
module FamilyEntry (Result : Set) (read-global : ℕ → ℕ → Result) where
  leaf : ℕ → ℕ → Bool → ℕ
  leaf low high false = low
  leaf low high true = high

  body : ℕ → ℕ → Maybe Result
  body target zero = nothing
  body target (suc fuel) = just (read-global target fuel)

  checked : ℕ → ℕ → ℕ → Maybe Result
  checked target candidate fuel with compare candidate target
  ... | less _ = body target fuel
  ... | equal _ = body candidate fuel
  ... | greater _ = body target fuel

  agrees : ∀ target candidate fuel →
    checked target candidate fuel ≡ body target fuel
  agrees target candidate fuel with compare candidate target
  ... | less _ = refl
  ... | equal refl = refl
  ... | greater _ = refl

  ordinary : ℕ → ℕ → Bool → ℕ → Maybe Result
  ordinary low high false fuel = body low fuel
  ordinary low high true fuel = body high fuel

  dispatch : ∀ low high tag candidate fuel →
    checked (leaf low high tag) candidate fuel ≡ ordinary low high tag fuel
  dispatch low high false candidate fuel = agrees low candidate fuel
  dispatch low high true candidate fuel = agrees high candidate fuel

-- Specializing a constructor split to a local result. A symbolic environment
-- keeps the origins of its slots. Reading an origin gives the same value as
-- first materializing the whole environment and reading the corresponding slot.
module CaseProjection {V Origin : Set} (read : Origin → V) where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Slot {A : Set} : List A → Set where
    here : ∀ {x xs} → Slot (x ∷ xs)
    there : ∀ {x xs} → Slot xs → Slot (x ∷ xs)

  get : ∀ {A xs} → Slot {A} xs → A
  get (here {x}) = x
  get (there i) = get i

  materialize : List Origin → List V
  materialize [] = []
  materialize (x ∷ xs) = read x ∷ materialize xs

  slot : ∀ {xs} → Slot xs → Slot (materialize xs)
  slot here = here
  slot (there i) = there (slot i)

  projection : ∀ {xs} (i : Slot xs) → get (slot i) ≡ read (get i)
  projection here = refl
  projection (there i) = projection i

  -- A Bound (Var i) introduces another reference to the very same origin.
  alias : ∀ {xs} (i : Slot xs) → get (here {x = read (get i)} {materialize xs}) ≡ get (slot i)
  alias here = refl
  alias (there i) = alias i

------------------------------------------------------------------------
-- Erasing equality evidence

-- The evaluator compares normal endpoint syntax. This model starts with
-- the equality evidence of a successful comparison and proves the two
-- outcomes using ordinary equality elimination.
module EraseEquality where
  data Comparison {a} {A : Set a} (x y : A) : Set a where
    equal : x ≡ y → Comparison x y
    stuck : Comparison x y

  erase : ∀ {a} {A : Set a} {x y : A} →
    Comparison x y → (proof : x ≡ y) → x ≡ y
  erase (equal refl) _ = refl
  erase stuck proof = proof

  same-endpoints : ∀ {a} {A : Set a} {x : A} (proof : x ≡ x) →
    erase (equal refl) proof ≡ refl
  same-endpoints proof = refl

  waits-for-endpoints : ∀ {a} {A : Set a} {x y : A} (proof : x ≡ y) →
    erase stuck proof ≡ proof
  waits-for-endpoints proof = refl

------------------------------------------------------------------------
-- Demanded operands

-- A call to a function whose clause may discard an argument evaluates an
-- operand only when the selected leaf reads its cell. Every other cell
-- holds a fixed value. In this model a term can read a cell, combine two
-- results, or bind a result for its body. If two environments agree on
-- each cell that the term reads, evaluation gives the same result. Replacing
-- the cells outside a read mask therefore preserves the value.
module DemandedOperands (V : Set) (unread : V) (combine : V → V → V) where
  data Term : Set where
    var : ℕ → Term
    lit : V → Term
    node : Term → Term → Term
    bind : Term → Term → Term

  lookup : List V → ℕ → V
  lookup [] _ = unread
  lookup (x ∷ _) zero = x
  lookup (_ ∷ xs) (suc n) = lookup xs n

  evaluate : List V → Term → V
  evaluate ρ (var n) = lookup ρ n
  evaluate ρ (lit v) = v
  evaluate ρ (node s t) = combine (evaluate ρ s) (evaluate ρ t)
  evaluate ρ (bind s t) = evaluate (evaluate ρ s ∷ ρ) t

  -- The cells a term reads, by de Bruijn index. A body under a binder
  -- reads index n of the enclosing environment as index suc n.
  data Reads : Term → ℕ → Set where
    here : ∀ {n} → Reads (var n) n
    left : ∀ {s t n} → Reads s n → Reads (node s t) n
    right : ∀ {s t n} → Reads t n → Reads (node s t) n
    bound : ∀ {s t n} → Reads s n → Reads (bind s t) n
    under : ∀ {s t n} → Reads t (suc n) → Reads (bind s t) n

  combine-both : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → combine a b ≡ combine a′ b′
  combine-both refl refl = refl

  demanded : ∀ ρ σ t → (∀ n → Reads t n → lookup ρ n ≡ lookup σ n) →
    evaluate ρ t ≡ evaluate σ t
  demanded ρ σ (var n) agree = agree n here
  demanded ρ σ (lit v) agree = refl
  demanded ρ σ (node s t) agree =
    combine-both (demanded ρ σ s (λ n r → agree n (left r)))
      (demanded ρ σ t (λ n r → agree n (right r)))
  demanded ρ σ (bind s t) agree =
    demanded (evaluate ρ s ∷ ρ) (evaluate σ s ∷ σ) t extended
    where
      extended : ∀ n → Reads t n →
        lookup (evaluate ρ s ∷ ρ) n ≡ lookup (evaluate σ s ∷ σ) n
      extended zero r = demanded ρ σ s (λ n r′ → agree n (bound r′))
      extended (suc n) r = agree n (under r)

  -- Keep the cells in a mask and put the unread value everywhere else.
  pick : Bool → V → V
  pick true x = x
  pick false x = unread

  restrict : (ℕ → Bool) → List V → List V
  restrict mask [] = []
  restrict mask (x ∷ xs) = pick (mask zero) x ∷ restrict (λ n → mask (suc n)) xs

  picked : ∀ {b} x → b ≡ true → pick b x ≡ x
  picked x refl = refl

  kept : ∀ mask ρ n → mask n ≡ true → lookup (restrict mask ρ) n ≡ lookup ρ n
  kept mask [] n read = refl
  kept mask (x ∷ xs) zero read = picked x read
  kept mask (x ∷ xs) (suc n) read = kept (λ k → mask (suc k)) xs n read

  restricted : ∀ mask ρ t → (∀ n → Reads t n → mask n ≡ true) →
    evaluate (restrict mask ρ) t ≡ evaluate ρ t
  restricted mask ρ t covers =
    demanded (restrict mask ρ) ρ t (λ n r → kept mask ρ n (covers n r))
