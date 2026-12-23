{-# OPTIONS --safe --without-K #-}

module metas_readback where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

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
