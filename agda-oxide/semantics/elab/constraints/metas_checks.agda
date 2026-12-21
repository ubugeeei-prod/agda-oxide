{-# OPTIONS --safe --without-K #-}

module metas_checks where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module InferredLargeDomains where
  open import Agda.Primitive using (Level; lsuc; Setω)

  record Carrier (l : Level) : Set (lsuc l) where
    field A : Set l

  record Witness (r : (l : Level) → Carrier l) : Set where

  at-level : ∀ {l r} → Witness r → Carrier l
  at-level {l} {r} _ = r l

  at-level-β : ∀ {l r} (w : Witness r) → at-level {l} w ≡ r l
  at-level-β w = refl

  record Packed : Setω where
    field contents : (l : Level) → Set l

  pack : ∀ t → Packed
  pack t = record { contents = t }

  pack-β : ∀ (t : (l : Level) → Set l) l → Packed.contents (pack t) l ≡ t l
  pack-β t l = refl

module IrrelevantEvidence where
  data Evidence : ℕ → Set where
    step : (n : ℕ) → Evidence (suc n)

  probe : (n : ℕ) → .(Evidence n) → ℕ
  probe zero _ = zero
  probe (suc n) _ = n

  inherit : (n : ℕ) (witness : Evidence n) → probe n _ ≡ probe n witness
  inherit n witness = refl

  insensitive : (n : ℕ) (left right : Evidence n) → probe n left ≡ probe n right
  insensitive n left right = refl

  reduction : probe 4 (step 3) ≡ 3
  reduction = refl

-- An obligation covers a hole only if forcing its solution exposes that
-- hole. In the fragment below each application supplies one argument
-- and each lambda or clause binder consumes one. At a constructor, or
-- at a binder with no argument left, the index can ignore the tail.
module Coverage where
  data Head : Set where
    rigid : Head
    hole : ℕ → Head

  data Code : Set where
    unknown : Head → Code
    construct : Code
    supply : Code → Code
    bind : Code → Code

  expose : Code → ℕ → Head
  expose (unknown h) n = h
  expose construct n = rigid
  expose (supply c) n = expose c (suc n)
  expose (bind c) zero = rigid
  expose (bind c) (suc n) = expose c n

  data Skip : Code → ℕ → Set where
    made : ∀ {n} → Skip construct n
    waiting : ∀ {c} → Skip (bind c) zero
    pushed : ∀ {c n} → Skip c (suc n) → Skip (supply c) n
    consumed : ∀ {c n} → Skip c n → Skip (bind c) (suc n)

  no-hole : ∀ {c n} → Skip c n → expose c n ≡ rigid
  no-hole made = refl
  no-hole waiting = refl
  no-hole (pushed p) = no-hole p
  no-hole (consumed p) = no-hole p

-- The store check is sufficient, but a different open entry need not
-- occur in the solution. In that case read the solution as before.
module PendingSolutions where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Bool using (Bool; true; false)

  data Entry : Set where
    solved kept pending : Entry

  closed : List Entry → Bool
  closed [] = true
  closed (pending ∷ xs) = false
  closed (solved ∷ xs) = closed xs
  closed (kept ∷ xs) = closed xs

  data ContainsPending : List Entry → Set where
    here : ∀ {xs} → ContainsPending (pending ∷ xs)
    there : ∀ {x xs} → ContainsPending xs → ContainsPending (x ∷ xs)

  -- Every pending variable found by readback must have an entry.
  survey : ∀ {xs} → ContainsPending xs → closed xs ≡ false
  survey here = refl
  survey (there {pending} _) = refl
  survey (there {kept} p) = survey p
  survey (there {solved} p) = survey p

  -- The ordinary applied-pair check requires a solution even for kept
  -- variables. A rollback that exposes a pending entry defeats this check.
  all-solved : List Entry → Bool
  all-solved [] = true
  all-solved (solved ∷ xs) = all-solved xs
  all-solved (kept ∷ xs) = false
  all-solved (pending ∷ xs) = false

  settled : ∀ xs → all-solved xs ≡ true → closed xs ≡ true
  settled [] p = refl
  settled (solved ∷ xs) p = settled xs p
  settled (kept ∷ xs) ()
  settled (pending ∷ xs) ()

  reopened : ∀ {xs} → ContainsPending xs → all-solved xs ≡ false
  reopened here = refl
  reopened (there {pending} _) = refl
  reopened (there {kept} _) = refl
  reopened (there {solved} p) = reopened p

  -- Extra assignments cannot invalidate a successful survey.
  data Assigned : List Entry → List Entry → Set where
    done : Assigned [] []
    solve : ∀ {x xs ys} → Assigned xs ys → Assigned (x ∷ xs) (solved ∷ ys)
    keep : ∀ {x xs ys} → Assigned xs ys → Assigned (x ∷ xs) (x ∷ ys)

  stable : ∀ {xs ys} → Assigned xs ys → closed xs ≡ true → closed ys ≡ true
  stable done eq = eq
  stable (solve {pending} _) ()
  stable (solve {solved} more) eq = stable more eq
  stable (solve {kept} more) eq = stable more eq
  stable (keep {pending} _) ()
  stable (keep {solved} more) eq = stable more eq
  stable (keep {kept} more) eq = stable more eq

-- A retry can read a type, adopt record fields or check erasure. The
-- first two observations are impossible for a stable data constructor.
-- Its fields can still contain holes. Their store entries are checked
-- independently when the declaration closes.
module ConstructorRetries where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Head : Set where
    ordinary : Head
    other : Head

  data Task : Set where
    retry : Head → Bool → ℕ → Task
    erase : ℕ → Task

  -- An erasure check and an informative retry both visit their token.
  visits : List Task → List ℕ
  visits [] = []
  visits (retry ordinary _ _ ∷ ts) = visits ts
  visits (retry other false _ ∷ ts) = visits ts
  visits (retry other true i ∷ ts) = i ∷ visits ts
  visits (erase i ∷ ts) = i ∷ visits ts

  trim : List Task → List Task
  trim [] = []
  trim (retry ordinary _ _ ∷ ts) = trim ts
  trim (retry other b i ∷ ts) = retry other b i ∷ trim ts
  trim (erase i ∷ ts) = erase i ∷ trim ts

  prepend : ∀ i {xs ys : List ℕ} → xs ≡ ys → (i ∷ xs) ≡ (i ∷ ys)
  prepend i refl = refl

  same-visits : ∀ ts → visits (trim ts) ≡ visits ts
  same-visits [] = refl
  same-visits (retry ordinary _ _ ∷ ts) = same-visits ts
  same-visits (retry other false _ ∷ ts) = same-visits ts
  same-visits (retry other true i ∷ ts) = prepend i (same-visits ts)
  same-visits (erase i ∷ ts) = prepend i (same-visits ts)

-- Record-field readback can conservatively retain the parent on
-- exhaustion. A complete readback keeps precisely the pending parents.
module PendingFields where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Probe : Set where
    full : Probe
    bounded : ℕ → Probe

  retry : Probe → List Bool → Bool
  retry _ [] = false
  retry _ (true ∷ _) = true
  retry full (false ∷ xs) = retry full xs
  retry (bounded zero) (false ∷ _) = true
  retry (bounded (suc n)) (false ∷ xs) = retry (bounded n) xs

  retain-pending : ∀ n xs → retry full xs ≡ true → retry (bounded n) xs ≡ true
  retain-pending n [] ()
  retain-pending n (true ∷ xs) p = refl
  retain-pending zero (false ∷ xs) p = refl
  retain-pending (suc n) (false ∷ xs) p = retain-pending n xs p

  closed : retry full (false ∷ false ∷ []) ≡ false
  closed = refl

  incomplete : retry (bounded 1) (false ∷ false ∷ []) ≡ true
  incomplete = refl
