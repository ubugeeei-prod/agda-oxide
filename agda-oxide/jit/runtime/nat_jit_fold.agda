{-# OPTIONS --safe --without-K #-}

module nat_jit_fold where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import nat_jit_plan using (Registers; LoopOutcome; finish)
open import nat_jit_emit using (Step; advance; countdown; timeout)

-- Split a fold into a prefix and a residual loop. A summary has to
-- reproduce the prefix's accumulator, including its failure bit.
record State : Set where
  constructor state
  field
    index : Nat
    acc : Registers

step-state : Step → State → State
step-state step (state i a) = state (suc i) (advance step i a)

prefix : Step → Nat → State → State
prefix step zero s = s
prefix step (suc k) s = prefix step k (step-state step s)

run : Step → Nat → Nat → State → LoopOutcome
run step fuel left (state i a) = countdown step fuel left i a

split : ∀ step k fuel left s →
  run step (k + fuel) (k + left) s ≡ run step fuel left (prefix step k s)
split step zero fuel left s = refl
split step (suc k) fuel left (state i a) =
  split step k fuel left (state (suc i) (advance step i a))

-- At zero remaining fuel the last live step may still fail. Its failure
-- wins over exhaustion, even after summarizing a prefix.
last : ∀ step k left s →
  run step (k + zero) (k + suc left) s ≡
  timeout (finish (State.acc (step-state step (prefix step k s))))
last step k left s = split step k zero (suc left) s

-- Exact reuse in a batch requires equality of complete inputs, even
-- when two different inputs select the same table slot.
reuse : ∀ (execute : Nat → LoopOutcome) i j → i ≡ j → execute i ≡ execute j
reuse execute i .i refl = refl
