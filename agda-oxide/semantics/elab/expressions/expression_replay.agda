{-# OPTIONS --safe --without-K #-}

module expression_replay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Source text reads by the lexical state around it. An operand that waits
-- keeps the state of the place where it is written.
module Lexical (State Source Term : Set) (read : State → Source → Term) where
  record Waiting : Set where
    constructor waiting
    field
      written-in : State
      source : Source

  postpone : State → Source → Waiting
  postpone = waiting

  -- A replay reads in the kept state and then returns to the present one.
  replay : State → Waiting → Σ Term (λ _ → State)
  replay now (waiting written source) = read written source , now

  -- However the state has changed since, a replay gives the term that
  -- checking at once would have given.
  same-term : ∀ written now source →
    fst (replay now (postpone written source)) ≡ read written source
  same-term written now source = refl

  replay-all : State → List Waiting → Σ (List Term) (λ _ → State)
  replay-all now [] = [] , now
  replay-all now (operand ∷ rest) =
    fst (replay now operand) ∷ fst (replay-all now rest) ,
    snd (replay-all now rest)

  -- Replays leave no trace on the state of what is checked after them.
  returns : ∀ now operands → snd (replay-all now operands) ≡ now
  returns now [] = refl
  returns now (_ ∷ rest) = returns now rest
