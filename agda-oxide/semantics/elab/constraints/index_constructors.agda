{-# OPTIONS --safe --without-K #-}

module index_constructors where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

open import index_equations using (¬_)

-- Decision 0757. A relevant payload carries a dependent irrelevant
-- witness. The payload equation retains the whole path between the
-- packed values, including any nontrivial loops in the payload.
module IrrelevantField (A : Set) (P : A → Set) where
  data Packed : Set where
    pack : (x : A) → .(P x) → Packed

  payload : Packed → A
  payload (pack x _) = x

  project : ∀ {p q} → p ≡ q → payload p ≡ payload q
  project refl = refl

  lift : ∀ p q → payload p ≡ payload q → p ≡ q
  lift (pack x _) (pack y _) refl = refl

  project-lift : ∀ p q (e : payload p ≡ payload q) → project (lift p q e) ≡ e
  project-lift (pack x _) (pack y _) refl = refl

  lift-project : ∀ p q (e : p ≡ q) → lift p q (project e) ≡ e
  lift-project (pack x _) ._ refl = refl

-- Asking for equality of the witnesses as well would be unsound.
module WitnessCounterexample where
  open IrrelevantField ℕ (λ _ → Bool) using (pack)

  same-payload : pack 0 true ≡ pack 0 false
  same-payload = refl

  different : ¬ (true ≡ false)
  different ()

  no-recovery : ¬ (∀ (u v : Bool) → pack 0 u ≡ pack 0 v → u ≡ v)
  no-recovery recover = different (recover true false same-payload)

-- Decisions 0757 and 0759. Number fields in the order in which they
-- reach the solver. An erased pair occupies a slot even though it adds
-- no equation. The output records the source slots of pending equations.
module FieldPositions (forced : ℕ → Bool) where
  data Field : Set where
    both-erased convertible unresolved : Field

  retain : ℕ → Field → Bool
  retain i both-erased = false
  retain i unresolved = true
  retain i convertible with forced i
  ... | true = false
  ... | false = true

  collect : ℕ → List Field → List ℕ → List ℕ
  collect i [] pending = pending
  collect i (f ∷ fs) pending with retain i f
  ... | true = collect (suc i) fs (i ∷ pending)
  ... | false = collect (suc i) fs pending

  selected : ℕ → List Field → List ℕ
  selected i [] = []
  selected i (f ∷ fs) with retain i f
  ... | true = i ∷ selected (suc i) fs
  ... | false = selected (suc i) fs

  reverse-onto : List ℕ → List ℕ → List ℕ
  reverse-onto [] ys = ys
  reverse-onto (x ∷ xs) ys = reverse-onto xs (x ∷ ys)

  -- Preserve multiplicities and the order of the pending suffix.
  order : ∀ i fs pending → collect i fs pending ≡ reverse-onto (selected i fs) pending
  order i [] pending = refl
  order i (f ∷ fs) pending with retain i f
  ... | true = order (suc i) fs (i ∷ pending)
  ... | false = order (suc i) fs pending

  data _∈_ (j : ℕ) : List ℕ → Set where
    head : ∀ {js} → j ∈ (j ∷ js)
    tail : ∀ {i js} → j ∈ js → j ∈ (i ∷ js)

  -- A retained field at absolute slot j in an input starting at i.
  data Required (i : ℕ) : List Field → ℕ → Set where
    first : ∀ {f fs} → retain i f ≡ true → Required i (f ∷ fs) i
    later : ∀ {f fs j} → Required (suc i) fs j → Required i (f ∷ fs) j

  ordinary : ∀ i fs → forced i ≡ false → Required i (convertible ∷ fs) i
  ordinary i fs h = first required
    where
    required : retain i convertible ≡ true
    required rewrite h = refl

  preserved : ∀ i fs {pending j} → j ∈ pending → j ∈ collect i fs pending
  preserved i [] p = p
  preserved i (f ∷ fs) p with retain i f
  ... | true = preserved (suc i) fs (tail p)
  ... | false = preserved (suc i) fs p

  complete : ∀ {i fs j} pending → Required i fs j → j ∈ collect i fs pending
  complete {i} {f ∷ fs} pending (first h) rewrite h = preserved (suc i) fs head
  complete {i} {f ∷ fs} pending (later req) with retain i f
  ... | true = complete (i ∷ pending) req
  ... | false = complete pending req

  data Source (i : ℕ) (fs : List Field) (pending : List ℕ) (j : ℕ) : Set where
    old : j ∈ pending → Source i fs pending j
    new : Required i fs j → Source i fs pending j

  -- Every output entry comes either from the pending list or from a
  -- required slot. Skipped fields cannot contribute spurious entries.
  source : ∀ i fs pending {j} → j ∈ collect i fs pending → Source i fs pending j
  source i [] pending p = old p
  source i (f ∷ fs) pending p with retain i f in kept
  ... | true with source (suc i) fs (i ∷ pending) p
  ...   | old head = new (first kept)
  ...   | old (tail q) = old q
  ...   | new req = new (later req)
  source i (f ∷ fs) pending p | false with source (suc i) fs pending p
  ...   | old q = old q
  ...   | new req = new (later req)

-- In mk : (n x : ℕ) → .ℕ → R n the solver sees the erased field,
-- then x, then n. Even when x agrees definitionally it stays pending.
module MixedFields where
  forced : ℕ → Bool
  forced 2 = true
  forced _ = false

  open FieldPositions forced using (both-erased; convertible; unresolved; collect)

  keep-payload : collect 0 (both-erased ∷ convertible ∷ convertible ∷ []) [] ≡ (1 ∷ [])
  keep-payload = refl

  keep-unsolved-index :
    collect 0 (both-erased ∷ convertible ∷ unresolved ∷ []) [] ≡ (2 ∷ 1 ∷ [])
  keep-unsolved-index = refl
