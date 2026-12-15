{-# OPTIONS --safe --without-K #-}

module nat_jit_emit where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

open import nat_jit_plan
  using
    (Trace; result; guard; Outcome; represented; overflow; reference; either;
    sticky; preservation; Args; empty; push; bind; Registers; pair; collect;
    finish; finish-collect; select; Transfer; LoopOutcome; stopped;
    exhausted; tail-reference; TailRegisters; frame; loop; tail-native;
    failure-first; Agrees; tail-preserves; merge-tail)

-- Natural primitive recursion. A step reads its predecessor index and the
-- previous answer. An overflowing operand poisons the entire computation.
Step : Set
Step = N.Nat → N.Nat → Trace

apply-step : Step → N.Nat → Outcome → Outcome
apply-step _ _ overflow = overflow
apply-step step k (represented a) = reference (step k a)

recursive : Trace → Step → N.Nat → Outcome
recursive z _ N.zero = reference z
recursive z step (N.suc k) = apply-step step k (recursive z step k)

advance : Step → N.Nat → Registers → Registers
advance step k (pair failed a) = collect failed (step k a)

advance-preserves : (step : Step) (k : N.Nat) (acc : Registers) →
  E._≡_ (finish (advance step k acc)) (apply-step step k (finish acc))
advance-preserves step k (pair B.false a)
  rewrite finish-collect B.false (step k a) = preservation (step k a)
advance-preserves step k (pair B.true a)
  rewrite finish-collect B.true (step k a) = sticky (step k a)

-- At zero fuel the current step still runs. Its overflow takes priority
-- over the failed request to enter the loop again.
timeout : Outcome → LoopOutcome
timeout overflow = stopped overflow
timeout (represented _) = exhausted

countdown : Step → N.Nat → N.Nat → N.Nat → Registers → LoopOutcome
countdown _ _ N.zero _ acc = stopped (finish acc)
countdown step N.zero (N.suc _) k acc = timeout (finish (advance step k acc))
countdown step (N.suc fuel) (N.suc left) k acc =
  countdown step fuel left (N.suc k) (advance step k acc)

bottom-up : Trace → Step → N.Nat → N.Nat → LoopOutcome
bottom-up z step fuel n = countdown step fuel n N.zero (collect B.false z)

-- A backend can exit immediately on failure instead of carrying the
-- sticky flag through all remaining iterations.
advance-failed : (step : Step) (k : N.Nat) (acc : Registers) →
  E._≡_ (finish acc) overflow → E._≡_ (finish (advance step k acc)) overflow
advance-failed step k acc bad rewrite advance-preserves step k acc | bad = E.refl

countdown-failed : (step : Step) (fuel left k : N.Nat) (acc : Registers) →
  E._≡_ (finish acc) overflow →
  E._≡_ (countdown step fuel left k acc) (stopped overflow)
countdown-failed _ _ N.zero _ acc bad rewrite bad = E.refl
countdown-failed step N.zero (N.suc _) k acc bad
  rewrite advance-failed step k acc bad = E.refl
countdown-failed step (N.suc fuel) (N.suc left) k acc bad =
  countdown-failed step fuel left (N.suc k) (advance step k acc)
    (advance-failed step k acc bad)

-- At entry to iteration k the accumulator represents f k.
initial : (z : Trace) → E._≡_ (finish (collect B.false z)) (reference z)
initial z rewrite finish-collect B.false z = preservation z

invariant : (z : Trace) (step : Step) (k : N.Nat) (acc : Registers) →
  E._≡_ (finish acc) (recursive z step k) →
  E._≡_ (finish (advance step k acc)) (recursive z step (N.suc k))
invariant z step k acc ih rewrite advance-preserves step k acc | ih = E.refl

data AtMost : N.Nat → N.Nat → Set where
  none : {m : N.Nat} → AtMost N.zero m
  more : {n m : N.Nat} → AtMost n m → AtMost (N.suc n) (N.suc m)

add-zero : (k : N.Nat) → E._≡_ (N._+_ k N.zero) k
add-zero N.zero = E.refl
add-zero (N.suc k) rewrite add-zero k = E.refl

shift : (k n : N.Nat) → E._≡_ (N._+_ k (N.suc n)) (N._+_ (N.suc k) n)
shift N.zero _ = E.refl
shift (N.suc k) n rewrite shift k n = E.refl

countdown-preserves : (z : Trace) (step : Step) (fuel left k : N.Nat)
                      (acc : Registers) → AtMost left fuel →
  E._≡_ (finish acc) (recursive z step k) →
  E._≡_ (countdown step fuel left k acc)
         (stopped (recursive z step (N._+_ k left)))
countdown-preserves z step _ N.zero k acc none ih
  rewrite add-zero k | ih = E.refl
countdown-preserves z step (N.suc fuel) (N.suc left) k acc (more fits) ih
  rewrite shift k left =
  countdown-preserves z step fuel left (N.suc k) (advance step k acc) fits
    (invariant z step k acc ih)

bottom-up-preserves : (z : Trace) (step : Step) (fuel n : N.Nat) →
  AtMost n fuel →
  E._≡_ (bottom-up z step fuel n) (stopped (recursive z step n))
bottom-up-preserves z step fuel n fits =
  countdown-preserves z step fuel n N.zero (collect B.false z) fits (initial z)

-- With too little fuel we observe exactly one more step than the number
-- of permitted reentries. A later overflow cannot change this result.
countdown-short : (z : Trace) (step : Step) (fuel left k : N.Nat)
                  (acc : Registers) → AtMost (N.suc fuel) left →
  E._≡_ (finish acc) (recursive z step k) →
  E._≡_ (countdown step fuel left k acc)
         (timeout (recursive z step (N._+_ k (N.suc fuel))))
countdown-short z step N.zero (N.suc _) k acc (more _) ih
  rewrite shift k N.zero | add-zero k | invariant z step k acc ih = E.refl
countdown-short z step (N.suc fuel) (N.suc left) k acc (more short) ih
  rewrite shift k (N.suc fuel) =
  countdown-short z step fuel left (N.suc k) (advance step k acc) short
    (invariant z step k acc ih)

bottom-up-short : (z : Trace) (step : Step) (fuel n : N.Nat) →
  AtMost (N.suc fuel) n →
  E._≡_ (bottom-up z step fuel n) (timeout (recursive z step (N.suc fuel)))
bottom-up-short z step fuel n short =
  countdown-short z step fuel n N.zero (collect B.false z) short (initial z)

-- A zero arm with no instructions returns its operand. Only the repeating
-- arm can add a failure. Its result word is dead even at zero fuel.
both : B.Bool → B.Bool → B.Bool
both B.false _ = B.false
both B.true b = b

single-split : N.Nat → B.Bool → B.Bool → N.Nat → Args → TailRegisters
single-split test setup fault base next =
  let repeat = select test B.false B.true
  in frame next base (either setup (both repeat fault)) repeat

single-split-preserves : (fuel : N.Nat) (emit : Args → TailRegisters)
  (test : N.Nat) (setup fault : B.Bool) (base : N.Nat) (next : Args) →
  E._≡_ (loop fuel emit (single-split test setup fault base next))
         (loop fuel emit (merge-tail test (frame next base setup B.false)
           (frame next N.zero (either setup fault) B.true)))
single-split-preserves _ _ N.zero B.false _ _ _ = E.refl
single-split-preserves _ _ N.zero B.true _ _ _ = E.refl
single-split-preserves fuel emit (N.suc n) setup fault base next
  with either setup fault | fuel
... | B.false | N.zero = E.refl
... | B.false | N.suc _ = E.refl
... | B.true  | N.zero = E.refl
... | B.true  | N.suc _ = E.refl

-- A recursive call may change one slot between two fixed argument lists.
-- Source arguments are in call order. The saved slots are in binding order.
append : Args → Args → Args
append empty ys = ys
append (push x xs) ys = push x (append xs ys)

bind-tail : (xs env tail : Args) →
  E._≡_ (bind xs (append env tail)) (append (bind xs env) tail)
bind-tail empty _ _ = E.refl
bind-tail (push x xs) env tail = bind-tail xs (push x env) tail

rebuild-slot : (before after env : Args) (k : N.Nat) →
  E._≡_ (bind (append before (push k after)) env)
         (append (bind after empty) (push k (bind before env)))
rebuild-slot empty after env k = bind-tail after empty (push k env)
rebuild-slot (push x xs) after env k = rebuild-slot xs after (push x env) k

module Fixed (before after : Args) (base : Args → Trace)
             (body : Args → N.Nat → Trace) where
  source : N.Nat → Args
  source k = bind (append before (push k after)) empty

  -- The caller saves both groups once per input. Only k changes in the loop.
  slots : N.Nat → Args
  slots k = append (bind after empty) (push k (bind before empty))

  consume : Args → Outcome → Outcome
  consume _ overflow = overflow
  consume args (represented a) = reference (body args a)

  -- At successor k the body reads the predecessor vector and f at k.
  original : N.Nat → Outcome
  original N.zero = reference (base (source N.zero))
  original (N.suc k) = consume (source k) (original k)

  seed : Trace
  seed = base (slots N.zero)

  update : Step
  update k = body (slots k)

  step-agrees : (k : N.Nat) (a : Outcome) →
    E._≡_ (apply-step update k a) (consume (source k) a)
  step-agrees _ overflow = E.refl
  step-agrees k (represented a)
    rewrite rebuild-slot before after empty k = E.refl

  fold-agrees : (n : N.Nat) → E._≡_ (recursive seed update n) (original n)
  fold-agrees N.zero rewrite rebuild-slot before after empty N.zero = E.refl
  fold-agrees (N.suc k) rewrite fold-agrees k = step-agrees k (original k)

  preserves : (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (bottom-up seed update fuel n) (stopped (original n))
  preserves fuel n fits
    rewrite bottom-up-preserves seed update fuel n fits | fold-agrees n = E.refl

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) n →
    E._≡_ (bottom-up seed update fuel n) (timeout (original (N.suc fuel)))
  short fuel n less
    rewrite bottom-up-short seed update fuel n less | fold-agrees (N.suc fuel)
    = E.refl

-- f b zero c = 1, f b (suc k) c = b * f b k c + c.
affine : Args → N.Nat → Trace
affine (push c (push k (push b empty))) a = result (N._+_ (N._*_ b a) c)
affine _ _ = guard B.true B.false (result 0)

module Example = Fixed (push 2 empty) (push 1 empty) (λ _ → result 1) affine

middle-slot : E._≡_ (bottom-up Example.seed Example.update 4 4)
                     (stopped (represented 31))
middle-slot = E.refl

-- Setting c to zero gives powers with the decreasing argument last.
module Power = Fixed (push 3 empty) empty (λ _ → result 1)
                     (λ xs → affine (push 0 xs))

power-example : E._≡_ (bottom-up Power.seed Power.update 3 3)
                       (stopped (represented 27))
power-example = E.refl

-- A scalar suffix consumes a successful helper result. Expose the control
-- decision so a skipped suffix is distinct from running it and ignoring it.
Suffix : Set
Suffix = N.Nat → Trace

data Exit : Set where
  return-overflow return-exhausted : Exit
  enter : Trace → Exit

dispatch : Suffix → LoopOutcome → Exit
dispatch _ (stopped overflow) = return-overflow
dispatch _ exhausted = return-exhausted
dispatch suffix (stopped (represented n)) = enter (suffix n)

retire : Exit → LoopOutcome
retire return-overflow = stopped overflow
retire return-exhausted = exhausted
retire (enter t) = stopped (finish (collect B.false t))

after-call : Suffix → LoopOutcome → LoopOutcome
after-call _ (stopped overflow) = stopped overflow
after-call _ exhausted = exhausted
after-call suffix (stopped (represented n)) = stopped (reference (suffix n))

suffix-preserves : (suffix : Suffix) (out : LoopOutcome) →
  E._≡_ (retire (dispatch suffix out)) (after-call suffix out)
suffix-preserves _ (stopped overflow) = E.refl
suffix-preserves _ exhausted = E.refl
suffix-preserves suffix (stopped (represented n))
  rewrite initial (suffix n) = E.refl

tail-suffix : (suffix : Suffix) (fuel : N.Nat) (step : Args → Transfer)
              (emit : Args → TailRegisters) → Agrees step emit → (args : Args) →
  E._≡_ (retire (dispatch suffix (tail-native fuel emit args)))
         (after-call suffix (tail-reference fuel step args))
tail-suffix suffix fuel step emit agrees args
  rewrite tail-preserves fuel step emit agrees args =
  suffix-preserves suffix (tail-reference fuel step args)

fold-suffix : (suffix : Suffix) (z : Trace) (step : Step) (fuel n : N.Nat) →
  AtMost n fuel →
  E._≡_ (retire (dispatch suffix (bottom-up z step fuel n)))
         (after-call suffix (stopped (recursive z step n)))
fold-suffix suffix z step fuel n fits
  rewrite bottom-up-preserves z step fuel n fits =
  suffix-preserves suffix (stopped (recursive z step n))

-- Even when the last step overflows, a short run never enters the suffix.
skip-timeout : (suffix : Suffix) (out : Outcome) →
  E._≡_ (retire (dispatch suffix (timeout out))) (timeout out)
skip-timeout _ overflow = E.refl
skip-timeout _ (represented _) = E.refl

short-suffix : (suffix : Suffix) (z : Trace) (step : Step) (fuel n : N.Nat) →
  AtMost (N.suc fuel) n →
  E._≡_ (retire (dispatch suffix (bottom-up z step fuel n)))
         (timeout (recursive z step (N.suc fuel)))
short-suffix suffix z step fuel n short
  rewrite bottom-up-short z step fuel n short =
  skip-timeout suffix (recursive z step (N.suc fuel))

-- Neither early exit reaches the suffix, even for a suffix like 0 * x
-- that would discard its input. Failure has priority over a pending repeat.
skip-overflow : (suffix : Suffix) (fuel : N.Nat) (emit : Args → TailRegisters)
                (next : Args) (n : N.Nat) (repeat : B.Bool) →
  E._≡_ (dispatch suffix (loop fuel emit (frame next n B.true repeat)))
         return-overflow
skip-overflow suffix fuel emit next n repeat
  rewrite failure-first fuel emit next n repeat = E.refl

skip-exhausted : (suffix : Suffix) (emit : Args → TailRegisters)
                 (next : Args) (n : N.Nat) →
  E._≡_ (dispatch suffix (loop N.zero emit (frame next n B.false B.true)))
         return-exhausted
skip-exhausted _ _ _ _ = E.refl

increment-power : E._≡_ (retire (dispatch (λ x → result (N.suc x))
  (bottom-up Power.seed Power.update 3 3))) (stopped (represented 28))
increment-power = E.refl
