{-# OPTIONS --safe --without-K #-}

module unify_clause_results where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A call returns the result of one of its clauses. When every clause
-- returns a head other than the one opposite the call, the equation has
-- no solution. When only one clause can return it, that clause applies.
module Results {Head : Set} where
  data Empty : Set where

  data _∈_ (h : Head) : List Head → Set where
    here : ∀ {hs} → h ∈ (h ∷ hs)
    there : ∀ {g hs} → h ∈ hs → h ∈ (g ∷ hs)

  data Excluded (h : Head) : List Head → Set where
    [] : Excluded h []
    _∷_ : ∀ {g hs} → (g ≡ h → Empty) → Excluded h hs → Excluded h (g ∷ hs)

  mismatch : ∀ {h r hs} → Excluded h hs → r ∈ hs → r ≡ h → Empty
  mismatch (other ∷ _) here same = other same
  mismatch (_ ∷ rest) (there found) same = mismatch rest found same

  -- A result with this head can only come from the remaining clause.
  only : ∀ {h c r hs} → Excluded h hs → r ∈ (c ∷ hs) → r ≡ h → r ≡ c
  only _ here _ = refl
  only rest (there found) same with mismatch rest found same
  ... | ()
