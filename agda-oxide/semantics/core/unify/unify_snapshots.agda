{-# OPTIONS --safe --without-K #-}

module unify_snapshots where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A comparison is a function of the state that its answer and its effects
-- depend on, together with the state it leaves behind.
module _ {State Answer : Set} (run : State → Σ Answer (λ _ → State)) where
  answer : State → Answer
  answer s = fst (run s)

  after : State → State
  after s = snd (run s)

  Undisturbed : State → Set
  Undisturbed s = after s ≡ s

  -- A run that left the state alone gives the same answer when repeated
  -- where it ended, so the first answer can stand for the second run,
  repeat : ∀ s → Undisturbed s → answer (after s) ≡ answer s
  repeat s same = at same
    where
    at : ∀ {s′} → s′ ≡ s → answer s′ ≡ answer s
    at refl = refl

  -- and skipping the second run leaves the same state behind.
  skip : ∀ s → Undisturbed s → after (after s) ≡ after s
  skip s same = at same
    where
    at : ∀ {s′} → s′ ≡ s → after s′ ≡ s′
    at refl = same
