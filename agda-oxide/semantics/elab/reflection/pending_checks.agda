{-# OPTIONS --safe --without-K #-}

module pending_checks where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {Check : Set} where

  _++_ : List Check → List Check → List Check
  [] ++ earlier = earlier
  (check ∷ new) ++ earlier = check ∷ (new ++ earlier)

  -- A queue whose tail is the one from before the computation.
  data Extends (before : List Check) : List Check → Set where
    same : Extends before before
    added : ∀ {queue} check → Extends before queue →
      Extends before (check ∷ queue)

  fresh : ∀ {before queue} → Extends before queue → List Check
  fresh same = []
  fresh (added check rest) = check ∷ fresh rest

  -- Only the new checks are taken out, and all of them.
  split : ∀ {before queue} (extends : Extends before queue) →
    fresh extends ++ before ≡ queue
  split same = refl
  split (added check rest) rewrite split rest = refl

  -- Settling can leave any new checks. The earlier ones stay behind them, in
  -- the same order, so that a later comparison of tails still finds them.
  restored : ∀ {before} (left : List Check) → Extends before (left ++ before)
  restored [] = same
  restored (check ∷ left) = added check (restored left)

  -- If none is left, the queue is what it was.
  unchanged : ∀ (before : List Check) → [] ++ before ≡ before
  unchanged before = refl
