{-# OPTIONS --safe --without-K #-}

module nat_erased where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)

open import nat_erased_state public
  using (odd; +-suc; double-even; tag-word; flip; tag-odd; double; offset; cell-even)
open import nat_erased_loop public
  using (Words; one; more; first; zeros; shaped; marker-first; recursion;
         iterate; trans; cong; fold-step; right-zero; fold-correct)


------------------------------------------------------------------------
-- A successor arm reuses its scrutinee

-- The predecessor bound by a successor arm is n ∸ 1 for a positive n, so
-- the successor of that predecessor is n itself and needs no range check.

reuse : (n : Nat) → suc (suc n - 1) ≡ suc n
reuse n = refl

------------------------------------------------------------------------
-- A selector evaluates both branches

-- The erased IR's If evaluates only the chosen branch. The HIR front end
-- reads a selector as a strict call, so a failure in the discarded
-- argument still rejects the input. The erased front end keeps that
-- contract: it evaluates both branches, then selects a word.

data Outcome : Set where
  value : Nat → Outcome
  overflow : Outcome

lazy : Bool → Outcome → Outcome → Outcome
lazy true t _ = t
lazy false _ f = f

strict : Bool → Outcome → Outcome → Outcome
strict _ overflow _ = overflow
strict _ (value _) overflow = overflow
strict c (value t) (value f) = lazy c (value t) (value f)

-- Where both branches succeed, the strict selection is the lazy one.
strict-agrees : (c : Bool) (t f : Nat) →
  strict c (value t) (value f) ≡ lazy c (value t) (value f)
strict-agrees c t f = refl

-- A failure in either branch fails the selection, whichever is chosen.
strict-left : (c : Bool) (f : Outcome) → strict c overflow f ≡ overflow
strict-left c f = refl

strict-right : (c : Bool) (t : Nat) →
  strict c (value t) overflow ≡ overflow
strict-right c t = refl
