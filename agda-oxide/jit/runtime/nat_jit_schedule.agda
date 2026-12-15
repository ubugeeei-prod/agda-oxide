{-# OPTIONS --safe --without-K #-}

module nat_jit_schedule where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

open import nat_jit_plan
  using
    (Trace; result; guard; Outcome; represented; overflow; reference; either;
    execute; preservation; Registers; pair; collect; finish; select;
    predecessor; stopped; exhausted)
open import nat_jit_emit
  using
    (Step; apply-step; recursive; advance; timeout; bottom-up; AtMost; none;
    more; shift; bottom-up-preserves; bottom-up-short)
open import nat_jit_budget
  using
    (Run; end; paid; outcome; spent; Stage; meter-fold; fold-outcome;
    fold-cost; fold-exhausted)
open import nat_jit_stride
  using
    (recover)

-- When only f k occurs on the right of f (suc (suc k)), the two
-- parities are independent. No fault from the other seed is observed.
module Older (base₀ base₁ : Trace) (body : Step) where
  source : N.Nat → Outcome
  source N.zero = reference base₀
  source (N.suc N.zero) = reference base₁
  source (N.suc (N.suc k)) = apply-step body k (source k)

  parity : N.Nat → N.Nat
  parity N.zero = N.zero
  parity (N.suc N.zero) = N.suc N.zero
  parity (N.suc (N.suc n)) = parity n

  half : N.Nat → N.Nat
  half N.zero = N.zero
  half (N.suc N.zero) = N.zero
  half (N.suc (N.suc n)) = N.suc (half n)

  twice : N.Nat → N.Nat
  twice N.zero = N.zero
  twice (N.suc n) = N.suc (N.suc (twice n))

  rejoin : (n : N.Nat) → E._≡_ (N._+_ (twice (half n)) (parity n)) n
  rejoin N.zero = E.refl
  rejoin (N.suc N.zero) = E.refl
  rejoin (N.suc (N.suc n)) rewrite rejoin n = E.refl

  -- A positive remaining count always allows subtracting two.
  even-count : (n : N.Nat) → E._≡_ (N._-_ n (parity n)) (twice (half n))
  even-count n with recover (twice (half n)) (parity n)
  ... | exact rewrite rejoin n = exact

  by-two : (fuel left i : N.Nat) → Registers → Run fuel
  by-two _ N.zero _ acc = end (stopped (finish acc))
  by-two N.zero (N.suc _) i acc = end (timeout (finish (advance body i acc)))
  by-two (N.suc fuel) (N.suc left) i acc with advance body i acc
  ... | pair B.true _ = end (stopped overflow)
  ... | pair B.false x =
    paid (by-two fuel (predecessor left) (N.suc (N.suc i)) (pair B.false x))

  seed : N.Nat → Trace
  seed n = select (parity n) base₀ base₁

  run : Stage
  run fuel n =
    by-two fuel (N._-_ n (parity n)) (parity n) (collect B.false (seed n))

  -- At step j the body sees its original source index 2j + parity n.
  index : N.Nat → N.Nat → N.Nat
  index n j = N._+_ (twice j) (parity n)

  update : N.Nat → Step
  update n j = body (index n j)

  prefix : (n j : N.Nat) →
    E._≡_ (recursive (seed n) (update n) j) (source (index n j))
  prefix N.zero N.zero = E.refl
  prefix (N.suc N.zero) N.zero = E.refl
  prefix (N.suc (N.suc n)) N.zero = prefix n N.zero
  prefix n (N.suc j) rewrite prefix n j with source (index n j)
  ... | overflow = E.refl
  ... | represented _ = E.refl

  -- Equality of complete runs includes the first failure and all charges.
  simulate : (n fuel left j : N.Nat) (acc : Registers) →
    E._≡_ (by-two fuel (twice left) (index n j) acc)
           (meter-fold (update n) fuel left j acc)
  simulate _ _ N.zero _ _ = E.refl
  simulate _ N.zero (N.suc _) _ (pair _ _) = E.refl
  simulate n (N.suc fuel) (N.suc left) j (pair failed x)
    with collect failed (body (index n j) x)
  ... | pair B.true _ = E.refl
  ... | pair B.false y
    rewrite simulate n fuel left (N.suc j) (pair B.false y) = E.refl

  metered : (fuel n : N.Nat) →
    E._≡_ (run fuel n)
           (meter-fold (update n) fuel (half n) N.zero (collect B.false (seed n)))
  metered fuel n rewrite even-count n =
    simulate n fuel (half n) N.zero (collect B.false (seed n))

  evaluated : (fuel n : N.Nat) →
    E._≡_ (outcome (run fuel n)) (bottom-up (seed n) (update n) fuel (half n))
  evaluated fuel n rewrite metered fuel n =
    fold-outcome (update n) fuel (half n) N.zero (collect B.false (seed n))

  preserves : (fuel n : N.Nat) → AtMost (half n) fuel →
    E._≡_ (outcome (run fuel n)) (stopped (source n))
  preserves fuel n enough
    rewrite evaluated fuel n
          | bottom-up-preserves (seed n) (update n) fuel (half n) enough
          | prefix n (half n) | rejoin n = E.refl

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) (half n) →
    E._≡_ (outcome (run fuel n)) (timeout (source (index n (N.suc fuel))))
  short fuel n less
    rewrite evaluated fuel n
          | bottom-up-short (seed n) (update n) fuel (half n) less
          | prefix n (N.suc fuel) = E.refl

  cost : (fuel n y : N.Nat) →
    E._≡_ (outcome (run fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel n)) (half n)
  cost fuel n y ok rewrite metered fuel n =
    fold-cost (update n) fuel (half n) N.zero (collect B.false (seed n)) y ok

  exhausted-cost : (fuel n : N.Nat) →
    E._≡_ (outcome (run fuel n)) exhausted → E._≡_ (spent (run fuel n)) fuel
  exhausted-cost fuel n out rewrite metered fuel n =
    fold-exhausted (update n) fuel (half n) N.zero (collect B.false (seed n)) out

-- With only f (suc k), every positive input starts at the second seed.
-- The first application uses body 0, even though the seed index is 1.
module Recent (base₀ base₁ : Trace) (body : Step) where
  source : N.Nat → Outcome
  source N.zero = reference base₀
  source (N.suc N.zero) = reference base₁
  source (N.suc (N.suc k)) = apply-step body k (source (N.suc k))

  run : Stage
  run _ N.zero = end (stopped (execute B.false base₀))
  run fuel (N.suc n) = meter-fold body fuel n N.zero (collect B.false base₁)

  prefix : (n : N.Nat) → E._≡_ (recursive base₁ body n) (source (N.suc n))
  prefix N.zero = E.refl
  prefix (N.suc n) rewrite prefix n = E.refl

  preserves : (fuel n : N.Nat) → AtMost (predecessor n) fuel →
    E._≡_ (outcome (run fuel n)) (stopped (source n))
  preserves _ N.zero _ rewrite preservation base₀ = E.refl
  preserves fuel (N.suc n) enough
    rewrite fold-outcome body fuel n N.zero (collect B.false base₁)
          | bottom-up-preserves base₁ body fuel n enough | prefix n = E.refl

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) (predecessor n) →
    E._≡_ (outcome (run fuel n)) (timeout (source (N.suc (N.suc fuel))))
  short _ N.zero ()
  short fuel (N.suc n) less
    rewrite fold-outcome body fuel n N.zero (collect B.false base₁)
          | bottom-up-short base₁ body fuel n less | prefix (N.suc fuel) = E.refl

  cost : (fuel n y : N.Nat) →
    E._≡_ (outcome (run fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel n)) (predecessor n)
  cost _ N.zero _ _ = E.refl
  cost fuel (N.suc n) y ok =
    fold-cost body fuel n N.zero (collect B.false base₁) y ok

  exhausted-cost : (fuel n : N.Nat) →
    E._≡_ (outcome (run fuel n)) exhausted → E._≡_ (spent (run fuel n)) fuel
  exhausted-cost _ N.zero ()
  exhausted-cost fuel (N.suc n) out =
    fold-exhausted body fuel n N.zero (collect B.false base₁) out

-- Each unused seed would overflow if selected. The step sums the
-- visited indices, distinguishing both the initial index and stride.
bad-seed : Trace
bad-seed = guard B.true B.false (result 0)

add-index : Step
add-index k x = result (N._+_ k x)

older-even : E._≡_ (Older.run (result 1) bad-seed add-index 2 4)
                    (paid (paid (end (stopped (represented 3)))))
older-even = E.refl

older-odd : E._≡_ (Older.run bad-seed (result 1) add-index 2 5)
                   (paid (paid (end (stopped (represented 5)))))
older-odd = E.refl

recent-positive : E._≡_ (Recent.run bad-seed (result 1) add-index 2 3)
                         (paid (paid (end (stopped (represented 2)))))
recent-positive = E.refl

recent-zero : E._≡_ (Recent.run (result 1) bad-seed add-index 0 0)
                     (end (stopped (represented 1)))
recent-zero = E.refl

-- Only a live step may use these bounds. Write a positive remaining
-- count as suc left, or suc (suc left) on the older parity path.
module LiveIndex where
  padded : (left k : N.Nat) → AtMost k (N._+_ left k)
  padded _ N.zero = none
  padded left (N.suc k) rewrite shift left k = more (padded left k)

  ordinary : (left k : N.Nat) → AtMost (N.suc k) (N._+_ (N.suc left) k)
  ordinary left k = more (padded left k)

  data NextTwo (k n : N.Nat) : Set where
    both-fit : AtMost (N.suc k) n → AtMost (N.suc (N.suc k)) n → NextTwo k n

  -- Rolling and Recent start one term ahead. Older consumes two
  -- remaining units per step. The resulting input bounds coincide.
  rolling-recent : (left k : N.Nat) → NextTwo k (N.suc (N._+_ (N.suc left) k))
  rolling-recent left k =
    both-fit (ordinary (N.suc left) k) (more (ordinary left k))

  older : (left k : N.Nat) → NextTwo k (N._+_ (N.suc (N.suc left)) k)
  older = rolling-recent

  no-overflow : {i n limit : N.Nat} → AtMost i n → AtMost n limit →
    E._≡_ (N._<_ limit i) B.false
  no-overflow none _ = E.refl
  no-overflow (more step) (more fits) = no-overflow step fits

  neither-overflows : {k n limit : N.Nat} → NextTwo k n → AtMost n limit →
    E._≡_ (either (N._<_ limit (N.suc k)) (N._<_ limit (N.suc (N.suc k)))) B.false
  neither-overflows (both-fit first second) fits
    rewrite no-overflow first fits | no-overflow second fits = E.refl
