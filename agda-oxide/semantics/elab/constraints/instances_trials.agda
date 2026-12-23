{-# OPTIONS --safe --without-K #-}

module instances_trials where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)

-- A class may depend on the entire relation. Comparing at its function
-- type permits the pointwise wrapper without exchanging the endpoints.
module RelationEta {A : Set} (C : (A → A → Set) → Set) where
  pointwise : (A → A → Set) → A → A → Set
  pointwise R x y = R x y

  recover : (R : A → A → Set) → C (pointwise R) → C R
  recover R witness = witness

  unchanged : (R : A → A → Set) (w : C (pointwise R)) → recover R w ≡ w
  unchanged R w = refl

module RelationOrder where
  data Step : Bool → Bool → Set where
    advance : Step false true

  Witness : (Bool → Bool → Set) → Set
  Witness R = R false true

  open RelationEta Witness using (recover)

  forward : Witness Step
  forward = recover Step advance

  data Empty : Set where

  reverse-impossible : Witness (λ x y → Step y x) → Empty
  reverse-impossible ()

-- A trial prepends constraints to a saved queue. A successful retry
-- must solve that prefix at the very same assignment. The untouched
-- suffix still requires evidence at that assignment.
module TrialReplay (Store Goal : Set) (Holds : Store → Goal → Set) where
  infixr 5 _++_
  _++_ : List Goal → List Goal → List Goal
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  data Solved (s : Store) : List Goal → Set where
    done : Solved s []
    step : ∀ {g gs} → Holds s g → Solved s gs → Solved s (g ∷ gs)

  restore : ∀ {s t new saved} → s ≡ t → Solved t new → Solved s saved →
            Solved s (new ++ saved)
  restore refl done prior = prior
  restore refl (step proof rest) prior = step proof (restore refl rest prior)

  saved-required : ∀ {s saved} (new : List Goal) →
                   Solved s (new ++ saved) → Solved s saved
  saved-required [] evidence = evidence
  saved-required (_ ∷ new) (step _ evidence) = saved-required new evidence

  prefix-required : ∀ {s} (new saved : List Goal) →
                    Solved s (new ++ saved) → Solved s new
  prefix-required [] saved evidence = done
  prefix-required (_ ∷ new) saved (step proof rest) =
    step proof (prefix-required new saved rest)
