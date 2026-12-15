{-# OPTIONS --safe --without-K #-}

module nat_jit_budget where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

open import nat_jit_plan
  using
    (Trace; result; Outcome; represented; overflow; reference; execute;
    preservation; Args; Registers; pair; finish; predecessor; Transfer;
    failed-step; answer; tail-call; LoopOutcome; stopped; exhausted; resume)
open import nat_jit_emit
  using
    (Step; recursive; advance; timeout; countdown; bottom-up;
    countdown-failed; AtMost; none; more; add-zero; shift;
    bottom-up-preserves; bottom-up-short)

-- One input owns the budget. Each paid reentry leaves one less unit in
-- the rest of the run, including any later loops on that input.
data Run : N.Nat → Set where
  end : {fuel : N.Nat} → LoopOutcome → Run fuel
  paid : {fuel : N.Nat} → Run fuel → Run (N.suc fuel)

outcome : {fuel : N.Nat} → Run fuel → LoopOutcome
outcome (end out) = out
outcome (paid r) = outcome r

remaining : {fuel : N.Nat} → Run fuel → N.Nat
remaining {fuel} (end _) = fuel
remaining (paid r) = remaining r

spent : {fuel : N.Nat} → Run fuel → N.Nat
spent (end _) = N.zero
spent (paid r) = N.suc (spent r)

accounted : {fuel : N.Nat} (r : Run fuel) →
  E._≡_ (N._+_ (spent r) (remaining r)) fuel
accounted (end _) = E.refl
accounted (paid r) rewrite accounted r = E.refl

-- Only taking a backedge costs fuel. Inspecting a final step is free.
meter : (fuel : N.Nat) → (Args → Transfer) → Transfer → Run fuel
meter _ _ failed-step = end (stopped overflow)
meter _ _ (answer n) = end (stopped (represented n))
meter N.zero _ (tail-call _) = end exhausted
meter (N.suc fuel) step (tail-call next) = paid (meter fuel step (step next))

meter-preserves : (fuel : N.Nat) (step : Args → Transfer) (t : Transfer) →
  E._≡_ (outcome (meter fuel step t)) (resume fuel step t)
meter-preserves _ _ failed-step = E.refl
meter-preserves _ _ (answer _) = E.refl
meter-preserves N.zero _ (tail-call _) = E.refl
meter-preserves (N.suc fuel) step (tail-call next) =
  meter-preserves fuel step (step next)

Stage : Set
Stage = (fuel : N.Nat) → N.Nat → Run fuel

-- Preserve all earlier charges. Evaluate the next stage only on success.
follow : {fuel : N.Nat} → Run fuel → Stage → Run fuel
follow (paid r) next = paid (follow r next)
follow (end exhausted) _ = end exhausted
follow (end (stopped overflow)) _ = end (stopped overflow)
follow {fuel} (end (stopped (represented n))) next = next fuel n

handoff : {fuel : N.Nat} (r : Run fuel) (next : Stage) (n : N.Nat) →
  E._≡_ (outcome r) (stopped (represented n)) →
  E._≡_ (outcome (follow r next)) (outcome (next (remaining r) n))
handoff (paid r) next n ok = handoff r next n ok
handoff (end (stopped (represented n))) _ .n E.refl = E.refl

spent-together : {fuel : N.Nat} (r : Run fuel) (next : Stage) (n : N.Nat) →
  E._≡_ (outcome r) (stopped (represented n)) →
  E._≡_ (spent (follow r next)) (N._+_ (spent r) (spent (next (remaining r) n)))
spent-together (paid r) next n ok
  rewrite spent-together r next n ok = E.refl
spent-together (end (stopped (represented n))) _ .n E.refl = E.refl

-- Failure retains the entire first run, including its unused budget.
stop-overflow : {fuel : N.Nat} (r : Run fuel) (next : Stage) →
  E._≡_ (outcome r) (stopped overflow) → E._≡_ (follow r next) r
stop-overflow (paid r) next bad rewrite stop-overflow r next bad = E.refl
stop-overflow (end _) _ E.refl = E.refl

stop-exhausted : {fuel : N.Nat} (r : Run fuel) (next : Stage) →
  E._≡_ (outcome r) exhausted → E._≡_ (follow r next) r
stop-exhausted (paid r) next bad rewrite stop-exhausted r next bad = E.refl
stop-exhausted (end _) _ E.refl = E.refl

-- Stages compose without introducing a new entry budget.
chain : Stage → Stage → Stage
chain first next fuel n = follow (first fuel n) next

bounded : {fuel : N.Nat} (r : Run fuel) → AtMost (spent r) fuel
bounded (end _) = none
bounded (paid r) = more (bounded r)

entry-bound : (first next : Stage) (n : N.Nat) →
  AtMost (spent (chain first next 4096 n)) 4096
entry-bound first next n = bounded (chain first next 4096 n)

-- With the last unit spent, a second loop may return but cannot reenter.
zero-handoff : (first second : Args → Transfer) (n : N.Nat)
               (t : N.Nat → Transfer) →
  E._≡_ (chain (λ fuel x → meter fuel first (answer x))
               (λ fuel x → meter fuel second (t x)) 0 n)
         (end (resume 0 second (t n)))
zero-handoff first second n t with t n
... | failed-step = E.refl
... | answer _ = E.refl
... | tail-call _ = E.refl

-- The guard selects the whole stage, including its setup. An unselected
-- call writes zero to its own answer register without taking a backedge.
guarded : B.Bool → Stage → Stage
guarded B.false _ _ _ = end (stopped (represented N.zero))
guarded B.true stage fuel n = stage fuel n

inactive : (stage : Stage) (fuel n : N.Nat) →
  E._≡_ (guarded B.false stage fuel n) (end (stopped (represented N.zero)))
inactive _ _ _ = E.refl

inactive-fuel : {fuel : N.Nat} (r : Run fuel) (stage : Stage) →
  E._≡_ (remaining (follow r (guarded B.false stage))) (remaining r)
inactive-fuel (paid r) stage = inactive-fuel r stage
inactive-fuel (end exhausted) _ = E.refl
inactive-fuel (end (stopped overflow)) _ = E.refl
inactive-fuel (end (stopped (represented _))) _ = E.refl

-- A continuation that ignores the dead register observes exactly the
-- original run, even when an earlier stage has already failed.
bypass : {fuel : N.Nat} (r : Run fuel) (stage : Stage)
         (next : (k : N.Nat) → Run k) →
  E._≡_ (follow (follow r (guarded B.false stage)) (λ k _ → next k))
         (follow r (λ k _ → next k))
bypass (paid r) stage next rewrite bypass r stage next = E.refl
bypass (end exhausted) _ _ = E.refl
bypass (end (stopped overflow)) _ _ = E.refl
bypass (end (stopped (represented _))) _ _ = E.refl

-- A selected stage receives only the remainder of the successful prefix.
active-accounted : {fuel : N.Nat} (r : Run fuel) (stage : Stage) (n : N.Nat) →
  E._≡_ (outcome r) (stopped (represented n)) →
  E._≡_ (N._+_ (spent (follow r (guarded B.true stage)))
                (remaining (stage (remaining r) n))) fuel
active-accounted (paid r) stage n ok
  rewrite active-accounted r stage n ok = E.refl
active-accounted {fuel} (end (stopped (represented n))) stage .n E.refl =
  accounted (stage fuel n)

data Failure : LoopOutcome → Set where
  too-large : Failure (stopped overflow)
  out-of-fuel : Failure exhausted

active-first : {fuel : N.Nat} (r : Run fuel) (stage next : Stage)
               (n : N.Nat) {fault : LoopOutcome} → Failure fault →
  E._≡_ (outcome r) (stopped (represented n)) →
  E._≡_ (outcome (stage (remaining r) n)) fault →
  E._≡_ (follow (follow r (guarded B.true stage)) next) (follow r stage)
active-first (paid r) stage next n f ok bad
  rewrite active-first r stage next n f ok bad = E.refl
active-first {fuel} (end (stopped (represented n))) stage next .n
  too-large E.refl bad =
  stop-overflow (stage fuel n) next bad
active-first {fuel} (end (stopped (represented n))) stage next .n
  out-of-fuel E.refl bad =
  stop-exhausted (stage fuel n) next bad

-- Meter a fold with early exit. An overflowing step takes no backedge.
meter-fold : Step → (fuel left k : N.Nat) → Registers → Run fuel
meter-fold _ _ N.zero _ acc = end (stopped (finish acc))
meter-fold step N.zero (N.suc _) k acc =
  end (timeout (finish (advance step k acc)))
meter-fold step (N.suc fuel) (N.suc left) k acc with advance step k acc
... | pair B.true _ = end (stopped overflow)
... | pair B.false a = paid (meter-fold step fuel left (N.suc k) (pair B.false a))

fold-outcome : (step : Step) (fuel left k : N.Nat) (acc : Registers) →
  E._≡_ (outcome (meter-fold step fuel left k acc))
         (countdown step fuel left k acc)
fold-outcome _ _ N.zero _ _ = E.refl
fold-outcome _ N.zero (N.suc _) _ _ = E.refl
fold-outcome step (N.suc fuel) (N.suc left) k acc with advance step k acc
... | pair B.true a
  rewrite countdown-failed step fuel left (N.suc k) (pair B.true a) E.refl = E.refl
... | pair B.false a = fold-outcome step fuel left (N.suc k) (pair B.false a)

fold-cost : (step : Step) (fuel left k : N.Nat) (acc : Registers) (y : N.Nat) →
  E._≡_ (outcome (meter-fold step fuel left k acc)) (stopped (represented y)) →
  E._≡_ (spent (meter-fold step fuel left k acc)) left
fold-cost _ _ N.zero _ _ _ _ = E.refl
fold-cost step N.zero (N.suc _) k acc y ok
  with finish (advance step k acc) | ok
... | overflow | ()
... | represented _ | ()
fold-cost step (N.suc fuel) (N.suc left) k acc y ok with advance step k acc | ok
... | pair B.true _ | ()
... | pair B.false a | good
  rewrite fold-cost step fuel left (N.suc k) (pair B.false a) y good = E.refl

-- The helper supplies the accumulator, not the iteration count. Both
-- stages inherit the enclosing arm's guard and share one entry budget.
module Seeded (helper : Stage) (step : Step) (n fuel x : N.Nat) where
  fold : Stage
  fold left z = meter-fold step left n N.zero (pair B.false z)

  run : B.Bool → Run fuel
  run selected = chain (guarded selected helper) (guarded selected fold) fuel x

  skipped : E._≡_ (run B.false) (end (stopped (represented N.zero)))
  skipped = E.refl

  seed : Run fuel
  seed = helper fuel x

  failed : {fault : LoopOutcome} → Failure fault →
    E._≡_ (outcome seed) fault → E._≡_ (run B.true) seed
  failed too-large = stop-overflow seed fold
  failed out-of-fuel = stop-exhausted seed fold

  module _ (z : N.Nat) (ok : E._≡_ (outcome seed) (stopped (represented z))) where
    shared : E._≡_ (N._+_ (spent (run B.true))
                           (remaining (fold (remaining seed) z))) fuel
    shared = active-accounted seed fold z ok

    initialized : E._≡_ (outcome (run B.true))
                         (bottom-up (result z) step (remaining seed) n)
    initialized rewrite handoff seed (guarded B.true fold) z ok =
      fold-outcome step (remaining seed) n N.zero (pair B.false z)

    enough : AtMost n (remaining seed) →
      E._≡_ (outcome (run B.true)) (stopped (recursive (result z) step n))
    enough fits rewrite initialized =
      bottom-up-preserves (result z) step (remaining seed) n fits

    short : AtMost (N.suc (remaining seed)) n →
      E._≡_ (outcome (run B.true))
             (timeout (recursive (result z) step (N.suc (remaining seed))))
    short less rewrite initialized =
      bottom-up-short (result z) step (remaining seed) n less

    cost : (y : N.Nat) →
      E._≡_ (outcome (run B.true)) (stopped (represented y)) →
      E._≡_ (spent (run B.true)) (N._+_ (spent seed) n)
    cost y success
      rewrite handoff seed (guarded B.true fold) z ok
            | spent-together seed (guarded B.true fold) z ok
            | fold-cost step (remaining seed) n N.zero (pair B.false z) y success
      = E.refl

-- Each successor runs its helper at the current predecessor index and
-- accumulator. Only a successful return requests the outer backedge.
module Nested (helper : N.Nat → Stage) where
  reenter : Stage → Stage
  reenter _ N.zero _ = end exhausted
  reenter next (N.suc fuel) a = paid (next fuel a)

  run : N.Nat → N.Nat → Stage
  run N.zero _ _ a = end (stopped (represented a))
  run (N.suc left) k fuel a =
    follow (helper k fuel a) (reenter (run left (N.suc k)))

  module _ (left k fuel a : N.Nat) where
    inner : Run fuel
    inner = helper k fuel a

    next : Stage
    next = run left (N.suc k)

    -- A failed helper retains every charge and wins even at zero fuel.
    first-error : {fault : LoopOutcome} → Failure fault →
      E._≡_ (outcome inner) fault → E._≡_ (run (N.suc left) k fuel a) inner
    first-error too-large = stop-overflow inner (reenter next)
    first-error out-of-fuel = stop-exhausted inner (reenter next)

    module _ (b : N.Nat)
             (ok : E._≡_ (outcome inner) (stopped (represented b))) where
      no-reentry : E._≡_ (remaining inner) N.zero →
        E._≡_ (outcome (run (N.suc left) k fuel a)) exhausted
      no-reentry last rewrite handoff inner (reenter next) b ok | last = E.refl

      resume-at : (m : N.Nat) → E._≡_ (remaining inner) (N.suc m) →
        E._≡_ (outcome (run (N.suc left) k fuel a)) (outcome (next m b))
      resume-at m left-over
        rewrite handoff inner (reenter next) b ok | left-over = E.refl

      charges : (m : N.Nat) → E._≡_ (remaining inner) (N.suc m) →
        E._≡_ (spent (run (N.suc left) k fuel a))
               (N._+_ (spent inner) (N.suc (spent (next m b))))
      charges m left-over
        rewrite spent-together inner (reenter next) b ok | left-over = E.refl

  -- Count actual backedges separately, including on a failing run. Each
  -- paid step inside the helper belongs to it. Only a successful return
  -- with fuel left contributes an outer step.
  data Edge : Set where
    helper-edge outer-edge : Edge

  tally : Edge → (N.Nat → N.Nat → N.Nat) → {fuel : N.Nat} → Run fuel → N.Nat
  tally helper-edge later (paid r) = N.suc (tally helper-edge later r)
  tally outer-edge later (paid r) = tally outer-edge later r
  tally _ _ (end exhausted) = N.zero
  tally _ _ (end (stopped overflow)) = N.zero
  tally _ _ {N.zero} (end (stopped (represented _))) = N.zero
  tally helper-edge later {N.suc m} (end (stopped (represented b))) = later m b
  tally outer-edge later {N.suc m} (end (stopped (represented b))) =
    N.suc (later m b)

  ticks : Edge → N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
  ticks _ N.zero _ _ _ = N.zero
  ticks edge (N.suc left) k fuel a =
    tally edge (ticks edge left (N.suc k)) (helper k fuel a)

  cost : (left k fuel a : N.Nat) →
    E._≡_ (spent (run left k fuel a))
           (N._+_ (ticks helper-edge left k fuel a)
                   (ticks outer-edge left k fuel a))
  cost N.zero _ _ _ = E.refl
  cost (N.suc left) k fuel a = count (helper k fuel a)
    where
      count : {f : N.Nat} (r : Run f) →
        E._≡_ (spent (follow r (reenter (run left (N.suc k)))))
               (N._+_ (tally helper-edge (ticks helper-edge left (N.suc k)) r)
                       (tally outer-edge (ticks outer-edge left (N.suc k)) r))
      count (paid r) rewrite count r = E.refl
      count (end exhausted) = E.refl
      count (end (stopped overflow)) = E.refl
      count {N.zero} (end (stopped (represented _))) = E.refl
      count {N.suc f} (end (stopped (represented b)))
        rewrite cost left (N.suc k) f b
              | shift (ticks helper-edge left (N.suc k) f b)
                      (ticks outer-edge left (N.suc k) f b) = E.refl

  shared : (left k fuel a : N.Nat) →
    E._≡_ (N._+_ (N._+_ (ticks helper-edge left k fuel a)
                        (ticks outer-edge left k fuel a))
                  (remaining (run left k fuel a))) fuel
  shared left k fuel a with accounted (run left k fuel a)
  ... | balance rewrite cost left k fuel a = balance

  complete : (left k fuel a y : N.Nat) →
    E._≡_ (outcome (run left k fuel a)) (stopped (represented y)) →
    E._≡_ (ticks outer-edge left k fuel a) left
  complete N.zero _ _ _ _ _ = E.refl
  complete (N.suc left) k fuel a y ok = advance-count (helper k fuel a) ok
    where
      advance-count : {f : N.Nat} (r : Run f) →
        E._≡_ (outcome (follow r (reenter (run left (N.suc k)))))
               (stopped (represented y)) →
        E._≡_ (tally outer-edge (ticks outer-edge left (N.suc k)) r)
               (N.suc left)
      advance-count (paid r) good = advance-count r good
      advance-count (end exhausted) ()
      advance-count (end (stopped overflow)) ()
      advance-count {N.zero} (end (stopped (represented _))) ()
      advance-count {N.suc f} (end (stopped (represented b))) good
        rewrite complete left (N.suc k) f b y good = E.refl

-- Second-order primitive recursion without inner calls. Each base case
-- evaluates only its own trace. Larger inputs start with base₀, then base₁.
module Rolling (base₀ base₁ : Trace)
               (body : N.Nat → N.Nat → N.Nat → Trace) where
  step : (Trace → Outcome) → N.Nat → Outcome → Outcome → Outcome
  step _ _ _ overflow = overflow
  step _ _ overflow (represented _) = overflow
  step eval k (represented x) (represented y) = eval (body k x y)

  step-agrees : (k : N.Nat) (x y : Outcome) →
    E._≡_ (step (execute B.false) k x y) (step reference k x y)
  step-agrees _ _ overflow = E.refl
  step-agrees _ overflow (represented _) = E.refl
  step-agrees k (represented x) (represented y) = preservation (body k x y)

  f : N.Nat → Outcome
  f N.zero = reference base₀
  f (N.suc N.zero) = reference base₁
  f (N.suc (N.suc k)) = step reference k (f k) (f (N.suc k))

  -- Evaluate the next value before charging the backedge. Shift the
  -- newer register into the older slot and install the new answer.
  roll : (fuel left k : N.Nat) → Outcome → Outcome → Run fuel
  roll _ N.zero _ _ y = end (stopped y)
  roll N.zero (N.suc _) k x y = end (timeout (step (execute B.false) k x y))
  roll (N.suc fuel) (N.suc left) k x y with step (execute B.false) k x y
  ... | overflow = end (stopped overflow)
  ... | represented z = paid (roll fuel left (N.suc k) y (represented z))

  start : (fuel n : N.Nat) → Outcome → Run fuel
  start _ _ overflow = end (stopped overflow)
  start fuel n (represented x) =
    roll fuel (N.suc n) N.zero (represented x) (execute B.false base₁)

  run : Stage
  run _ N.zero = end (stopped (execute B.false base₀))
  run _ (N.suc N.zero) = end (stopped (execute B.false base₁))
  run fuel (N.suc (N.suc n)) = start fuel n (execute B.false base₀)

  zero-seed : (fuel : N.Nat) →
    E._≡_ (run fuel N.zero) (end (stopped (reference base₀)))
  zero-seed fuel rewrite preservation base₀ = E.refl

  one-seed : (fuel : N.Nat) →
    E._≡_ (run fuel (N.suc N.zero)) (end (stopped (reference base₁)))
  one-seed fuel rewrite preservation base₁ = E.refl

  start-agrees : (fuel n : N.Nat) (x : Outcome) →
    E._≡_ (start fuel n x) (roll fuel (N.suc n) N.zero x (reference base₁))
  start-agrees _ _ (represented _) rewrite preservation base₁ = E.refl
  start-agrees N.zero _ overflow with reference base₁
  ... | overflow = E.refl
  ... | represented _ = E.refl
  start-agrees (N.suc _) _ overflow with reference base₁
  ... | overflow = E.refl
  ... | represented _ = E.refl

  both-seeds : (fuel n : N.Nat) →
    E._≡_ (run fuel (N.suc (N.suc n)))
           (roll fuel (N.suc n) N.zero (f N.zero) (f (N.suc N.zero)))
  both-seeds fuel n rewrite preservation base₀ =
    start-agrees fuel n (reference base₀)

  -- A failed update exits early. Continuing with an overflowing newer
  -- register would have the same outcome at any remaining budget.
  failed : (fuel left k : N.Nat) (x : Outcome) →
    E._≡_ (outcome (roll fuel left k x overflow)) (stopped overflow)
  failed _ N.zero _ _ = E.refl
  failed N.zero (N.suc _) _ _ = E.refl
  failed (N.suc _) (N.suc _) _ _ = E.refl

  shift-pair : (fuel left k : N.Nat) (x y : Outcome) →
    E._≡_ (outcome (roll (N.suc fuel) (N.suc left) k x y))
           (outcome (roll fuel left (N.suc k) y (step reference k x y)))
  shift-pair fuel left k x y rewrite step-agrees k x y with step reference k x y
  ... | overflow rewrite failed fuel left (N.suc k) y = E.refl
  ... | represented _ = E.refl

  -- At index k the two registers contain consecutive source values.
  rolling-invariant : (fuel left k : N.Nat) → AtMost left fuel →
    E._≡_ (outcome (roll fuel left k (f k) (f (N.suc k))))
           (stopped (f (N.suc (N._+_ k left))))
  rolling-invariant _ N.zero k none rewrite add-zero k = E.refl
  rolling-invariant (N.suc fuel) (N.suc left) k (more fits)
    rewrite shift-pair fuel left k (f k) (f (N.suc k)) | shift k left =
    rolling-invariant fuel left (N.suc k) fits

  preserves : (fuel n : N.Nat) → AtMost (predecessor n) fuel →
    E._≡_ (outcome (run fuel n)) (stopped (f n))
  preserves _ N.zero _ rewrite preservation base₀ = E.refl
  preserves _ (N.suc N.zero) _ rewrite preservation base₁ = E.refl
  preserves fuel (N.suc (N.suc n)) fits rewrite both-seeds fuel n =
    rolling-invariant fuel (N.suc n) N.zero fits

  roll-cost : (fuel left k : N.Nat) (x y : Outcome) (a : N.Nat) →
    E._≡_ (outcome (roll fuel left k x y)) (stopped (represented a)) →
    E._≡_ (spent (roll fuel left k x y)) left
  roll-cost _ N.zero _ _ _ _ _ = E.refl
  roll-cost N.zero (N.suc _) k x y a ok
    with step (execute B.false) k x y | ok
  ... | overflow | ()
  ... | represented _ | ()
  roll-cost (N.suc fuel) (N.suc left) k x y a ok
    with step (execute B.false) k x y | ok
  ... | overflow | ()
  ... | represented z | good
    rewrite roll-cost fuel left (N.suc k) y (represented z) a good = E.refl

  cost : (fuel n a : N.Nat) →
    E._≡_ (outcome (run fuel n)) (stopped (represented a)) →
    E._≡_ (spent (run fuel n)) (predecessor n)
  cost _ N.zero _ _ = E.refl
  cost _ (N.suc N.zero) _ _ = E.refl
  cost fuel (N.suc (N.suc n)) a ok rewrite both-seeds fuel n =
    roll-cost fuel (N.suc n) N.zero (f N.zero) (f (N.suc N.zero)) a ok

  -- One final update is observed before a failed backedge charge.
  short-at : (fuel left k : N.Nat) → AtMost (N.suc fuel) left →
    E._≡_ (outcome (roll fuel left k (f k) (f (N.suc k))))
           (timeout (f (N.suc (N._+_ k (N.suc fuel)))))
  short-at N.zero (N.suc _) k (more _)
    rewrite shift k N.zero | add-zero k
          | step-agrees k (f k) (f (N.suc k)) = E.refl
  short-at (N.suc fuel) (N.suc left) k (more less)
    rewrite shift-pair fuel left k (f k) (f (N.suc k)) | shift k (N.suc fuel) =
    short-at fuel left (N.suc k) less

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) (predecessor n) →
    E._≡_ (outcome (run fuel n)) (timeout (f (N.suc (N.suc fuel))))
  short _ N.zero ()
  short _ (N.suc N.zero) ()
  short fuel (N.suc (N.suc n)) less rewrite both-seeds fuel n =
    short-at fuel (N.suc n) N.zero less

module Fibonacci = Rolling (result 0) (result 1) (λ _ x y → result (N._+_ x y))

fib-six : E._≡_ (outcome (Fibonacci.run 5 6)) (stopped (represented 8))
fib-six = E.refl

-- A timed-out fold has paid for every available backedge.
fold-exhausted : (step : Step) (fuel left k : N.Nat) (acc : Registers) →
  E._≡_ (outcome (meter-fold step fuel left k acc)) exhausted →
  E._≡_ (spent (meter-fold step fuel left k acc)) fuel
fold-exhausted _ _ N.zero _ _ ()
fold-exhausted _ N.zero (N.suc _) _ _ _ = E.refl
fold-exhausted step (N.suc fuel) (N.suc left) k acc out
  with advance step k acc | out
... | pair B.true _ | ()
... | pair B.false x | rest
  rewrite fold-exhausted step fuel left (N.suc k) (pair B.false x) rest = E.refl
