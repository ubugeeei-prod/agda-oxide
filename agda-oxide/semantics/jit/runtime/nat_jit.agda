{-# OPTIONS --safe --without-K #-}

module nat_jit where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

-- Each checked instruction supplies two facts in execution order.
-- The high half is nonzero, or the low half exceeds the host limit.
-- Addition needs only the second fact.
data Trace : Set where
  result : N.Nat → Trace
  guard : B.Bool → B.Bool → Trace → Trace

data Outcome : Set where
  represented : N.Nat → Outcome
  overflow : Outcome

reference : Trace → Outcome
reference (result n) = represented n
reference (guard B.true _ _) = overflow
reference (guard B.false B.true _) = overflow
reference (guard B.false B.false rest) = reference rest

either : B.Bool → B.Bool → B.Bool
either B.true _ = B.true
either B.false flag = flag

execute : B.Bool → Trace → Outcome
execute B.false (result n) = represented n
execute B.true (result _) = overflow
execute failed (guard high low rest) =
  execute (either (either failed high) low) rest

sticky : (t : Trace) → E._≡_ (execute B.true t) overflow
sticky (result _) = E.refl
sticky (guard _ _ rest) = sticky rest

-- A failure in an unused input still forces the entire entry to fail.
preservation : (t : Trace) → E._≡_ (execute B.false t) (reference t)
preservation (result _) = E.refl
preservation (guard B.true _ rest) = sticky rest
preservation (guard B.false B.true rest) = sticky rest
preservation (guard B.false B.false rest) = preservation rest

-- The lowering pass collects the spine in source order and binds
-- each value at index zero. Appending an argument puts it ahead
-- of all earlier bindings, including those inherited by the call.
data Args : Set where
  empty : Args
  push : N.Nat → Args → Args

snoc : Args → N.Nat → Args
snoc empty x = push x empty
snoc (push a rest) x = push a (snoc rest x)

bind : Args → Args → Args
bind empty env = env
bind (push a rest) env = bind rest (push a env)

last-bound : (args env : Args) (x : N.Nat) →
  E._≡_ (bind (snoc args x) env) (push x (bind args env))
last-bound empty env x = E.refl
last-bound (push a rest) env x = last-bound rest (push a env) x

-- Branches preserve the incoming flag. The compiled block selects two
-- words with the same condition, including when the other branch fails.
data Registers : Set where
  pair : B.Bool → N.Nat → Registers

collect : B.Bool → Trace → Registers
collect failed (result n) = pair failed n
collect failed (guard high low rest) =
  collect (either (either failed high) low) rest

finish : Registers → Outcome
finish (pair B.false n) = represented n
finish (pair B.true _) = overflow

finish-collect : (failed : B.Bool) (t : Trace) →
  E._≡_ (finish (collect failed t)) (execute failed t)
finish-collect B.false (result _) = E.refl
finish-collect B.true (result _) = E.refl
finish-collect B.false (guard high low rest) =
  finish-collect (either high low) rest
finish-collect B.true (guard high low rest) = finish-collect B.true rest

select : {A : Set} → N.Nat → A → A → A
select N.zero z _ = z
select (N.suc _) _ s = s

merge : N.Nat → Registers → Registers → Registers
merge n (pair f x) (pair g y) = pair (select n f g) (select n x y)

merge-zero : (z s : Registers) → E._≡_ (merge N.zero z s) z
merge-zero (pair _ _) (pair _ _) = E.refl

merge-suc : (n : N.Nat) (z s : Registers) →
  E._≡_ (merge (N.suc n) z s) s
merge-suc n (pair _ _) (pair _ _) = E.refl

predecessor : N.Nat → N.Nat
predecessor N.zero = N.zero
predecessor (N.suc n) = n

cases : B.Bool → N.Nat → Trace → (N.Nat → Trace) → Outcome
cases failed n z s =
  finish (merge n (collect failed z) (collect failed (s (predecessor n))))

choose : B.Bool → N.Nat → Trace → (N.Nat → Trace) → Outcome
choose failed N.zero z _ = execute failed z
choose failed (N.suc n) _ s = execute failed (s n)

cases-preserve : (failed : B.Bool) (n : N.Nat) (z : Trace) (s : N.Nat → Trace) →
  E._≡_ (cases failed n z s) (choose failed n z s)
cases-preserve failed N.zero z s
  rewrite merge-zero (collect failed z) (collect failed (s N.zero))
  = finish-collect failed z
cases-preserve failed (N.suc n) z s
  rewrite merge-suc n (collect failed z) (collect failed (s n))
  = finish-collect failed (s n)

-- A tail transfer replaces the complete argument vector in parallel.
-- Fuel counts reentries, so even at zero we evaluate the current step.
data Transfer : Set where
  failed-step : Transfer
  answer : N.Nat → Transfer
  tail-call : Args → Transfer

data LoopOutcome : Set where
  stopped : Outcome → LoopOutcome
  exhausted : LoopOutcome

resume : N.Nat → (Args → Transfer) → Transfer → LoopOutcome
resume _ _ failed-step = stopped overflow
resume _ _ (answer n) = stopped (represented n)
resume N.zero _ (tail-call _) = exhausted
resume (N.suc fuel) step (tail-call args) = resume fuel step (step args)

tail-reference : N.Nat → (Args → Transfer) → Args → LoopOutcome
tail-reference fuel step args = resume fuel step (step args)

-- Each selected branch supplies the next arguments, result, sticky failure
-- bit and repeat bit. Unused words may contain arbitrary values.
data TailRegisters : Set where
  frame : Args → N.Nat → B.Bool → B.Bool → TailRegisters

classify : TailRegisters → Transfer
classify (frame _ _ B.true _) = failed-step
classify (frame _ n B.false B.false) = answer n
classify (frame next _ B.false B.true) = tail-call next

exit-loop : TailRegisters → LoopOutcome
exit-loop (frame _ _ B.true _) = stopped overflow
exit-loop (frame _ _ B.false B.true) = exhausted
exit-loop (frame _ n B.false B.false) = stopped (represented n)

-- Only a successful repeat with positive fuel takes the backedge.
loop : N.Nat → (Args → TailRegisters) → TailRegisters → LoopOutcome
loop N.zero _ words = exit-loop words
loop (N.suc fuel) emit (frame next _ B.false B.true) =
  loop fuel emit (emit next)
loop (N.suc _) _ words = exit-loop words

tail-native : N.Nat → (Args → TailRegisters) → Args → LoopOutcome
tail-native fuel emit args = loop fuel emit (emit args)

-- A failed step cannot be masked by a pending repeat, including when
-- the last reentry has consumed all remaining fuel.
failure-first : (fuel : N.Nat) (emit : Args → TailRegisters)
                (next : Args) (n : N.Nat) (repeat : B.Bool) →
  E._≡_ (loop fuel emit (frame next n B.true repeat)) (stopped overflow)
failure-first N.zero _ _ _ _ = E.refl
failure-first (N.suc _) _ _ _ _ = E.refl

-- One-step agreement suffices for any implementation of the body.
Agrees : (Args → Transfer) → (Args → TailRegisters) → Set
Agrees step emit = (args : Args) → E._≡_ (step args) (classify (emit args))

loop-preserves : (fuel : N.Nat) (step : Args → Transfer)
                 (emit : Args → TailRegisters) → Agrees step emit →
                 (words : TailRegisters) →
  E._≡_ (loop fuel emit words) (resume fuel step (classify words))
loop-preserves fuel _ emit _ (frame next n B.true repeat) =
  failure-first fuel emit next n repeat
loop-preserves N.zero _ _ _ (frame _ _ B.false B.false) = E.refl
loop-preserves N.zero _ _ _ (frame _ _ B.false B.true) = E.refl
loop-preserves (N.suc _) _ _ _ (frame _ _ B.false B.false) = E.refl
loop-preserves (N.suc fuel) step emit agrees (frame next _ B.false B.true)
  rewrite agrees next = loop-preserves fuel step emit agrees (emit next)

tail-preserves : (fuel : N.Nat) (step : Args → Transfer)
                 (emit : Args → TailRegisters) → Agrees step emit →
                 (args : Args) →
  E._≡_ (tail-native fuel emit args) (tail-reference fuel step args)
tail-preserves fuel step emit agrees args
  rewrite agrees args = loop-preserves fuel step emit agrees (emit args)

-- The same condition selects every field, including all arguments.
-- An overflow in the unselected branch must not leak into the next state.
merge-tail : N.Nat → TailRegisters → TailRegisters → TailRegisters
merge-tail n (frame xs x f r) (frame ys y g s) =
  frame (select n xs ys) (select n x y) (select n f g) (select n r s)

merge-tail-preserves : (n : N.Nat) (z s : TailRegisters) →
  E._≡_ (merge-tail n z s) (select n z s)
merge-tail-preserves N.zero (frame _ _ _ _) (frame _ _ _ _) = E.refl
merge-tail-preserves (N.suc _) (frame _ _ _ _) (frame _ _ _ _) = E.refl

-- A concrete encoding for any reference step. Failure can leave repeat set.
encode-transfer : Transfer → TailRegisters
encode-transfer failed-step = frame empty N.zero B.true B.true
encode-transfer (answer n) = frame empty n B.false B.false
encode-transfer (tail-call next) = frame next N.zero B.false B.true

encode-preserves : (action : Transfer) →
  E._≡_ action (classify (encode-transfer action))
encode-preserves failed-step = E.refl
encode-preserves (answer _) = E.refl
encode-preserves (tail-call _) = E.refl

encoded : (Args → Transfer) → Args → TailRegisters
encoded step args = encode-transfer (step args)

agreement : (fuel : N.Nat) (step : Args → Transfer) (args : Args) →
  E._≡_ (tail-native fuel (encoded step) args) (tail-reference fuel step args)
agreement fuel step =
  tail-preserves fuel step (encoded step) (λ args → encode-preserves (step args))

entry-agreement : (step : Args → Transfer) (args : Args) →
  E._≡_ (tail-native 4096 (encoded step) args) (tail-reference 4096 step args)
entry-agreement = agreement 4096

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

-- At each reachable step the subtraction is exact.
recover : (a n : N.Nat) → E._≡_ (N._-_ (N._+_ a n) n) a
recover a N.zero rewrite add-zero a = E.refl
recover a (N.suc n) rewrite shift a n = recover a n

associate : (a x y : N.Nat) →
  E._≡_ (N._+_ (N._+_ a x) y) (N._+_ a (N._+_ x y))
associate N.zero _ _ = E.refl
associate (N.suc a) x y rewrite associate a x y = E.refl

-- The fixed stride may occur on either side of the source addition.
swap-sum : (x y : N.Nat) → E._≡_ (N._+_ x y) (N._+_ y x)
swap-sum x N.zero = add-zero x
swap-sum x (N.suc y) rewrite shift x y | swap-sum x y = E.refl

zero-distance : (n : N.Nat) → E._≡_ (N._*_ n 0) N.zero
zero-distance N.zero = E.refl
zero-distance (N.suc n) = zero-distance n

-- The stride is fixed for a call but may be zero at runtime.
-- At the bottom the seed receives a + n * stride. On return k rises
-- from zero while the parameter drops by the stride at each step.
-- Seed and body have no inner calls.
module RuntimeStride (d limit : N.Nat) (seed : N.Nat → Trace)
                     (body : N.Nat → Step) where
  stride : N.Nat
  stride = d

  distance : N.Nat → N.Nat
  distance n = N._*_ n stride

  position : N.Nat → N.Nat → N.Nat
  position a n = N._+_ a (distance n)

  source : N.Nat → N.Nat → Outcome
  source a N.zero = reference (seed a)
  source a (N.suc k) = apply-step (body a) k (source (N._+_ a stride) k)

  stationary : (a n : N.Nat) → E._≡_ d N.zero → E._≡_ (position a n) a
  stationary a n is-zero rewrite is-zero | zero-distance n = add-zero a

  left-source : N.Nat → N.Nat → Outcome
  left-source a N.zero = reference (seed a)
  left-source a (N.suc k) =
    apply-step (body a) k (left-source (N._+_ stride a) k)

  left-agrees : (a n : N.Nat) → E._≡_ (left-source a n) (source a n)
  left-agrees _ N.zero = E.refl
  left-agrees a (N.suc k)
    rewrite swap-sum stride a | left-agrees (N._+_ a stride) k = E.refl

  update : N.Nat → Step
  update top k = body (N._-_ top (distance (N.suc k))) k

  unwind : (a k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (position a (N.suc k))) k x)
           (apply-step (body a) k x)
  unwind _ _ overflow = E.refl
  unwind a k (represented _) rewrite recover a (distance (N.suc k)) = E.refl

  reversal : (a n : N.Nat) →
    E._≡_ (recursive (seed (position a n)) (update (position a n)) n) (source a n)
  reversal a N.zero rewrite add-zero a = E.refl
  reversal a (N.suc k) with reversal (N._+_ a stride) k
  ... | ih rewrite associate a stride (distance k) | ih =
    unwind a k (source (N._+_ a stride) k)

  -- Check the mathematical terminal sum before entering the fold.
  -- The sum also bounds its product, as proved below.
  start : (fuel n top : N.Nat) → B.Bool → Run fuel
  start _ _ _ B.true = end (stopped overflow)
  start fuel n top B.false =
    meter-fold (update top) fuel n N.zero (collect B.false (seed top))

  run : (fuel a n : N.Nat) → Run fuel
  run fuel a n = let top = position a n in start fuel n top (N._<_ limit top)

  in-range : (x y : N.Nat) → AtMost x y → E._≡_ (N._<_ y x) B.false
  in-range N.zero _ none = E.refl
  in-range (N.suc x) (N.suc y) (more le) = in-range x y le

  too-high : (x y : N.Nat) → AtMost (N.suc y) x → E._≡_ (N._<_ y x) B.true
  too-high (N.suc _) N.zero (more _) = E.refl
  too-high (N.suc x) (N.suc y) (more gt) = too-high x y gt

  overflow-first : (fuel a n : N.Nat) → AtMost (N.suc limit) (position a n) →
    E._≡_ (run fuel a n) (end (stopped overflow))
  overflow-first fuel a n gt rewrite too-high (position a n) limit gt = E.refl

  initialized : (fuel a n : N.Nat) → AtMost (position a n) limit →
    E._≡_ (outcome (run fuel a n))
           (bottom-up (seed (position a n)) (update (position a n)) fuel n)
  initialized fuel a n fits rewrite in-range (position a n) limit fits =
    fold-outcome (update (position a n)) fuel n N.zero
                 (collect B.false (seed (position a n)))

  preserves : (fuel a n : N.Nat) → AtMost (position a n) limit → AtMost n fuel →
    E._≡_ (outcome (run fuel a n)) (stopped (source a n))
  preserves fuel a n fits enough
    rewrite initialized fuel a n fits
          | bottom-up-preserves (seed (position a n)) (update (position a n))
                                fuel n enough
          | reversal a n = E.refl

  cost : (fuel a n y : N.Nat) →
    E._≡_ (outcome (run fuel a n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel a n)) n
  cost fuel a n y ok with N._<_ limit (position a n) | ok
  ... | B.true | ()
  ... | B.false | good =
    fold-cost (update (position a n)) fuel n N.zero
              (collect B.false (seed (position a n))) y good

  commute : (a x y : N.Nat) →
    E._≡_ (N._+_ a (N._+_ x y)) (N._+_ x (N._+_ a y))
  commute _ N.zero _ = E.refl
  commute a (N.suc x) y rewrite shift a (N._+_ x y) | commute a x y = E.refl

  split : (a n k : N.Nat) → AtMost k n →
    E._≡_ (position (position a (N._-_ n k)) k) (position a n)
  split a n N.zero none = add-zero (position a n)
  split a (N.suc n) (N.suc k) (more le)
    rewrite commute (position a (N._-_ n k)) stride (distance k)
          | split a n k le | commute a stride (distance n) = E.refl

  -- On a selected iteration take j = k + 1. The product subtracted
  -- from the terminal sum fits the same limit and cannot borrow.
  reconstruct : (a n j : N.Nat) → AtMost j n →
    E._≡_ (N._-_ (position a n) (distance j)) (position a (N._-_ n j))
  reconstruct a n j le with recover (position a (N._-_ n j)) (distance j)
  ... | exact rewrite split a n j le = exact

  weaken : {x y : N.Nat} → AtMost x y → AtMost x (N.suc y)
  weaken none = none
  weaken (more le) = more (weaken le)

  reflexive : (x : N.Nat) → AtMost x x
  reflexive N.zero = none
  reflexive (N.suc x) = more (reflexive x)

  transitive : {x y z : N.Nat} → AtMost x y → AtMost y z → AtMost x z
  transitive none _ = none
  transitive (more xy) (more yz) = more (transitive xy yz)

  summand : (a x : N.Nat) → AtMost x (N._+_ a x)
  summand N.zero x = reflexive x
  summand (N.suc a) x = weaken (summand a x)

  no-borrow : (a n j : N.Nat) → AtMost j n → AtMost (distance j) (position a n)
  no-borrow a n j le with summand (position a (N._-_ n j)) (distance j)
  ... | fits rewrite split a n j le = fits

  product-fits : (a n j : N.Nat) → AtMost j n → AtMost (position a n) limit →
    AtMost (distance j) limit
  product-fits a n j le fits = transitive (no-borrow a n j le) fits

  product-overflow : (fuel a n : N.Nat) → AtMost (N.suc limit) (distance n) →
    E._≡_ (run fuel a n) (end (stopped overflow))
  product-overflow fuel a n gt =
    overflow-first fuel a n (transitive gt (summand a (distance n)))

  -- A passing terminal sum guard suffices for every selected product.
  accepted : (x y : N.Nat) → E._≡_ (N._<_ y x) B.false → AtMost x y
  accepted N.zero _ _ = none
  accepted (N.suc _) N.zero ()
  accepted (N.suc x) (N.suc y) ok = more (accepted x y ok)

  selected-product : (a n j : N.Nat) → AtMost j n →
    E._≡_ (N._<_ limit (position a n)) B.false →
    E._≡_ (N._<_ limit (distance j)) B.false
  selected-product a n j le ok =
    in-range (distance j) limit
      (product-fits a n j le (accepted (position a n) limit ok))

  -- Checking both the product and sum gives the same overflow flag
  -- as the terminal sum in run, even when the stride is zero.
  terminal-guards : (a n : N.Nat) →
    let high = N._<_ limit (position a n) in
    E._≡_ (either (N._<_ limit (distance n)) high) high
  terminal-guards a n with N._<_ limit (position a n) in ok
  ... | B.false rewrite selected-product a n n (reflexive n) ok = E.refl
  ... | B.true with N._<_ limit (distance n)
  ...   | B.false = E.refl
  ...   | B.true = E.refl

  -- With short fuel the last attempted body is at k = fuel. Its
  -- overflow takes priority over exhaustion, just as in a plain fold.
  prefix : (a n k : N.Nat) → AtMost k n →
    E._≡_ (recursive (seed (position a n)) (update (position a n)) k)
           (source (position a (N._-_ n k)) k)
  prefix a n k le with reversal (position a (N._-_ n k)) k
  ... | agrees rewrite split a n k le = agrees

  short : (fuel a n : N.Nat) → AtMost (position a n) limit →
    AtMost (N.suc fuel) n →
    E._≡_ (outcome (run fuel a n))
           (timeout (source (position a (N._-_ n (N.suc fuel))) (N.suc fuel)))
  short fuel a n fits less
    rewrite initialized fuel a n fits
          | bottom-up-short (seed (position a n)) (update (position a n))
                            fuel n less
          | prefix a n (N.suc fuel) less = E.refl

  exhausted-cost : (fuel a n : N.Nat) →
    E._≡_ (outcome (run fuel a n)) exhausted →
    E._≡_ (spent (run fuel a n)) fuel
  exhausted-cost fuel a n bad with N._<_ limit (position a n) | bad
  ... | B.true | ()
  ... | B.false | timed-out =
    fold-exhausted (update (position a n)) fuel n N.zero
                   (collect B.false (seed (position a n))) timed-out

-- A unit stride needs no multiplication.
unit-distance : (n : N.Nat) → E._≡_ (N._*_ n 1) n
unit-distance N.zero = E.refl
unit-distance (N.suc n) rewrite unit-distance n = E.refl

module Strided (extra : N.Nat) = RuntimeStride (N.suc extra)
module Reversed = Strided N.zero

-- At the bound, seed 7 returns through parameters 4 and 1.
three-apart : E._≡_
  (Strided.run 2 7 result (λ a k x → result (N._+_ (N._-_ x a) k)) 2 1 2)
  (paid (paid (end (stopped (represented 3)))))
three-apart = E.refl

-- Bundle each parameter with its own stride. A fixed parameter uses
-- zero. The compiler checks terminal values before starting this fold.
data Slots : Set where
  done : Slots
  slot : N.Nat → N.Nat → Slots → Slots

values : Slots → Args
values done = empty
values (slot a _ xs) = push a (values xs)

next-call : Slots → Slots
next-call done = done
next-call (slot a d xs) = slot (N._+_ a d) d (next-call xs)

terminal : Slots → N.Nat → Slots
terminal done _ = done
terminal (slot a d xs) n = slot (N._+_ a (N._*_ n d)) d (terminal xs n)

rewind : Slots → N.Nat → Args
rewind done _ = empty
rewind (slot a d xs) n = push (N._-_ a (N._*_ n d)) (rewind xs n)

at-seed : (xs : Slots) → E._≡_ (terminal xs N.zero) xs
at-seed done = E.refl
at-seed (slot a d xs) rewrite add-zero a | at-seed xs = E.refl

same-end : (xs : Slots) (k : N.Nat) →
  E._≡_ (terminal (next-call xs) k) (terminal xs (N.suc k))
same-end done _ = E.refl
same-end (slot a d xs) k
  rewrite associate a d (N._*_ k d) | same-end xs k = E.refl

restore : (xs : Slots) (n : N.Nat) →
  E._≡_ (rewind (terminal xs n) n) (values xs)
restore done _ = E.refl
restore (slot a d xs) n
  rewrite recover a (N._*_ n d) | restore xs n = E.refl

-- A body can read and combine all the saved arguments at once.
module Mixed (seed : Args → Trace) (body : Args → Step) where
  source : Slots → N.Nat → Outcome
  source xs N.zero = reference (seed (values xs))
  source xs (N.suc k) = apply-step (body (values xs)) k (source (next-call xs) k)

  update : Slots → Step
  update top k = body (rewind top (N.suc k)) k

  unwind : (xs : Slots) (k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (terminal xs (N.suc k))) k x)
           (apply-step (body (values xs)) k x)
  unwind _ _ overflow = E.refl
  unwind xs k (represented _) rewrite restore xs (N.suc k) = E.refl

  reversal : (xs : Slots) (n : N.Nat) →
    let top = terminal xs n in
    E._≡_ (recursive (seed (values top)) (update top) n) (source xs n)
  reversal xs N.zero rewrite at-seed xs = E.refl
  reversal xs (N.suc k) with reversal (next-call xs) k
  ... | ih rewrite same-end xs k | ih = unwind xs k (source (next-call xs) k)

  run : (top : Slots) (fuel n : N.Nat) → Run fuel
  run top fuel n =
    meter-fold (update top) fuel n N.zero (collect B.false (seed (values top)))

  preserves : (xs : Slots) (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (outcome (run (terminal xs n) fuel n)) (stopped (source xs n))
  preserves xs fuel n enough
    rewrite fold-outcome (update (terminal xs n)) fuel n N.zero
              (collect B.false (seed (values (terminal xs n))))
          | bottom-up-preserves (seed (values (terminal xs n)))
                                (update (terminal xs n)) fuel n enough
          | reversal xs n = E.refl

  cost : (top : Slots) (fuel n y : N.Nat) →
    E._≡_ (outcome (run top fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run top fuel n)) n
  cost top fuel n y ok =
    fold-cost (update top) fuel n N.zero (collect B.false (seed (values top))) y ok

  -- Skip the outer calls that a short budget cannot reach. The last
  -- attempted step can still report overflow before exhaustion.
  descend : Slots → N.Nat → Slots
  descend xs N.zero = xs
  descend xs (N.suc skip) = descend (next-call xs) skip

  suffix-end : (xs : Slots) (skip k : N.Nat) →
    E._≡_ (terminal (descend xs skip) k) (terminal xs (N._+_ skip k))
  suffix-end xs N.zero k = E.refl
  suffix-end xs (N.suc skip) k
    rewrite suffix-end (next-call xs) skip k | same-end xs (N._+_ skip k) = E.refl

  rejoin-count : (n k : N.Nat) → AtMost k n → E._≡_ (N._+_ (N._-_ n k) k) n
  rejoin-count n N.zero none = add-zero n
  rejoin-count (N.suc n) (N.suc k) (more le)
    rewrite shift (N._-_ n k) k | rejoin-count n k le = E.refl

  prefix : (xs : Slots) (n k : N.Nat) → AtMost k n →
    let top = terminal xs n in
    E._≡_ (recursive (seed (values top)) (update top) k)
           (source (descend xs (N._-_ n k)) k)
  prefix xs n k le with reversal (descend xs (N._-_ n k)) k
  ... | ih rewrite suffix-end xs (N._-_ n k) k | rejoin-count n k le = ih

  short : (xs : Slots) (fuel n : N.Nat) → AtMost (N.suc fuel) n →
    E._≡_ (outcome (run (terminal xs n) fuel n))
           (timeout (source (descend xs (N._-_ n (N.suc fuel))) (N.suc fuel)))
  short xs fuel n less
    rewrite fold-outcome (update (terminal xs n)) fuel n N.zero
              (collect B.false (seed (values (terminal xs n))))
          | bottom-up-short (seed (values (terminal xs n)))
                            (update (terminal xs n)) fuel n less
          | prefix xs n (N.suc fuel) less = E.refl

  exhausted-cost : (top : Slots) (fuel n : N.Nat) →
    E._≡_ (outcome (run top fuel n)) exhausted →
    E._≡_ (spent (run top fuel n)) fuel
  exhausted-cost top fuel n bad =
    fold-exhausted (update top) fuel n N.zero (collect B.false (seed (values top))) bad

-- A fixed argument between two changing ones stays in place.
mixed-slots : Slots
mixed-slots = slot 2 3 (slot 1 0 (slot 4 6 done))

mixed-return : E._≡_ (rewind (terminal mixed-slots 5) 3)
                      (push 8 (push 1 (push 16 empty)))
mixed-return = E.refl

-- The middle argument supplies d to both neighbours. The last slot
-- advances by one independently of the runtime stride.
shared-slots : N.Nat → N.Nat → N.Nat → N.Nat → Slots
shared-slots a d b c = slot a d (slot d 0 (slot b d (slot c 1 done)))

shared-next : (a d b c : N.Nat) →
  E._≡_ (next-call (shared-slots a d b c))
         (shared-slots (N._+_ a d) d (N._+_ d b) (N._+_ c 1))
shared-next a d b c rewrite add-zero d | swap-sum b d = E.refl

shared-zero : (a b c n : N.Nat) →
  E._≡_ (terminal (shared-slots a 0 b c) n) (shared-slots a 0 b (N._+_ c n))
shared-zero a b c n
  rewrite zero-distance n | add-zero a | add-zero b | unit-distance n = E.refl

shared-return : E._≡_ (rewind (terminal (shared-slots 1 3 4 2) 5) 3)
                       (push 7 (push 3 (push 10 (push 4 empty))))
shared-return = E.refl

-- Saturating subtraction cannot distinguish an oversized product from
-- the largest representable value. Only the minuend must fit.
cap : N.Nat → N.Nat → N.Nat
cap N.zero _ = N.zero
cap (N.suc _) N.zero = N.zero
cap (N.suc limit) (N.suc x) = N.suc (cap limit x)

cap-fits : (limit x : N.Nat) → AtMost (cap limit x) limit
cap-fits N.zero _ = none
cap-fits (N.suc _) N.zero = none
cap-fits (N.suc limit) (N.suc x) = more (cap-fits limit x)

cap-exact : (limit x : N.Nat) → AtMost x limit → E._≡_ (cap limit x) x
cap-exact N.zero N.zero _ = E.refl
cap-exact (N.suc _) N.zero _ = E.refl
cap-exact (N.suc limit) (N.suc x) (more le) rewrite cap-exact limit x le = E.refl

capped-minus : (a limit x : N.Nat) → AtMost a limit →
  E._≡_ (N._-_ a (cap limit x)) (N._-_ a x)
capped-minus N.zero N.zero N.zero _ = E.refl
capped-minus N.zero N.zero (N.suc _) _ = E.refl
capped-minus _ (N.suc _) N.zero _ = E.refl
capped-minus N.zero (N.suc _) (N.suc _) _ = E.refl
capped-minus (N.suc a) (N.suc limit) (N.suc x) (more fits) =
  capped-minus a limit x fits

minus-sum : (a x y : N.Nat) →
  E._≡_ (N._-_ (N._-_ a x) y) (N._-_ a (N._+_ x y))
minus-sum _ N.zero _ = E.refl
minus-sum N.zero (N.suc _) N.zero = E.refl
minus-sum N.zero (N.suc _) (N.suc _) = E.refl
minus-sum (N.suc a) (N.suc x) y = minus-sum a x y

times-next : (d n : N.Nat) →
  E._≡_ (N._*_ d (N.suc n)) (N._+_ (N._*_ d n) d)
times-next N.zero _ = E.refl
times-next (N.suc d) n
  rewrite times-next d n | associate n (N._*_ d n) (N.suc d)
        | shift (N._*_ d n) d | shift n (N._+_ (N._*_ d n) d) = E.refl

-- A literal decrement and a fixed argument share this model. In
-- particular d = 0 leaves a unchanged at every depth.
module Decreasing (limit a d : N.Nat) (fits : AtMost a limit)
                  (seed : N.Nat → Trace) (body : N.Nat → Step) where
  descent : N.Nat → N.Nat
  descent N.zero = a
  descent (N.suc t) = N._-_ (descent t) d

  repeated : (t : N.Nat) → E._≡_ (descent t) (N._-_ a (N._*_ d t))
  repeated N.zero rewrite zero-distance d = E.refl
  repeated (N.suc t)
    rewrite repeated t | minus-sum a (N._*_ d t) d | times-next d t = E.refl

  position : N.Nat → N.Nat
  position t = N._-_ a (cap limit (N._*_ d t))

  reconstructed : (t : N.Nat) → E._≡_ (position t) (descent t)
  reconstructed t rewrite repeated t = capped-minus a limit (N._*_ d t) fits

  -- An oversized product sets the parameter to zero. The seed and
  -- body can still report their own arithmetic failures.
  saturated : (t : N.Nat) → AtMost limit (N._*_ d t) → E._≡_ (position t) N.zero
  saturated t high = full a limit (N._*_ d t) fits high
    where
      full : (x y z : N.Nat) → AtMost x y → AtMost y z →
        E._≡_ (N._-_ x (cap y z)) N.zero
      full _ N.zero _ none _ = E.refl
      full N.zero (N.suc _) (N.suc _) _ _ = E.refl
      full (N.suc x) (N.suc y) (N.suc z) (more xy) (more yz) = full x y z xy yz

  stationary : (t : N.Nat) → E._≡_ d N.zero → E._≡_ (position t) a
  stationary t fixed rewrite capped-minus a limit (N._*_ d t) fits | fixed = E.refl

  source : N.Nat → N.Nat → Outcome
  source x N.zero = reference (seed x)
  source x (N.suc k) = apply-step (body x) k (source (N._-_ x d) k)

  -- Read the original argument at the remaining depth. A saturated
  -- terminal value alone cannot reconstruct an earlier argument.
  update : N.Nat → Step
  update n k = body (position (predecessor (N._-_ n k))) k

  selected : (t k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (N._+_ (N.suc t) k)) k x)
           (apply-step (body (descent t)) k x)
  selected _ _ overflow = E.refl
  selected t k (represented _)
    rewrite recover (N.suc t) k | reconstructed t = E.refl

  -- After k completed steps there are t source calls left to unwind.
  prefix : (t k : N.Nat) →
    let n = N._+_ t k in
    E._≡_ (recursive (seed (position n)) (update n) k) (source (descent t) k)
  prefix t N.zero rewrite add-zero t | reconstructed t = E.refl
  prefix t (N.suc k) rewrite shift t k | prefix (N.suc t) k =
    selected t k (source (descent (N.suc t)) k)

  run : Stage
  run fuel n =
    meter-fold (update n) fuel n N.zero (collect B.false (seed (position n)))

  preserves : (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (outcome (run fuel n)) (stopped (source a n))
  preserves fuel n enough
    rewrite fold-outcome (update n) fuel n N.zero
              (collect B.false (seed (position n)))
          | bottom-up-preserves (seed (position n)) (update n) fuel n enough
          | prefix N.zero n = E.refl

  cost : (fuel n y : N.Nat) →
    E._≡_ (outcome (run fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel n)) n
  cost fuel n y ok =
    fold-cost (update n) fuel n N.zero (collect B.false (seed (position n))) y ok

-- With a = 3 and d = 2 the terminal product 4 exceeds the limit 3.
-- The seed sees zero. On the return the body reads 1 first, then 3.
saturated-return : E._≡_
  (Decreasing.run 3 3 2 (more (more (more none))) result
    (λ x k y → result (N._-_ x y)) 2 2)
  (paid (paid (end (stopped (represented 2)))))
saturated-return = E.refl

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

-- Booleans are the words 0 and 1 (decision 1317). The split that tests
-- a natural selects its first arm on 0, so on a Boolean word it takes the
-- arm of false. Both words fit any range check.
module BooleanWords where
  boolean-word : B.Bool → N.Nat
  boolean-word B.false = 0
  boolean-word B.true = 1

  chosen : {A : Set} → B.Bool → A → A → A
  chosen B.false f _ = f
  chosen B.true _ t = t

  selects : {A : Set} (b : B.Bool) (f t : A) →
    E._≡_ (select (boolean-word b) f t) (chosen b f t)
  selects B.false _ _ = E.refl
  selects B.true _ _ = E.refl

  in-range : (b : B.Bool) (limit : N.Nat) →
    E._≡_ (N._<_ (N.suc limit) (boolean-word b)) B.false
  in-range B.false _ = E.refl
  in-range B.true _ = E.refl

  -- Merging two register pairs on a Boolean word keeps the selected
  -- failure flag and value, as for a natural split.
  merges : (b : B.Bool) (z s : Registers) →
    E._≡_ (merge (boolean-word b) z s) (chosen b z s)
  merges B.false z s = merge-zero z s
  merges B.true z s = merge-suc 0 z s

-- A small record is a tuple of words during lowering (decision 1322).
-- A split whose arms return records selects each word on the same test.
-- That selects the whole tuple of the chosen arm.
module RecordWords where
  data SameLength : Args → Args → Set where
    no-fields : SameLength empty empty
    one-field : {x y : N.Nat} {xs ys : Args} →
      SameLength xs ys → SameLength (push x xs) (push y ys)

  fieldwise : N.Nat → Args → Args → Args
  fieldwise n (push x xs) (push y ys) = push (select n x y) (fieldwise n xs ys)
  fieldwise _ _ _ = empty

  merged-fields : (n : N.Nat) {xs ys : Args} → SameLength xs ys →
    E._≡_ (fieldwise n xs ys) (select n xs ys)
  merged-fields N.zero no-fields = E.refl
  merged-fields (N.suc _) no-fields = E.refl
  merged-fields N.zero (one-field same) rewrite merged-fields N.zero same = E.refl
  merged-fields (N.suc n) (one-field same)
    rewrite merged-fields (N.suc n) same = E.refl

  -- A projection of a constructed tuple reads the field without code.
  nth : N.Nat → Args → N.Nat
  nth _ empty = 0
  nth N.zero (push x _) = x
  nth (N.suc i) (push _ xs) = nth i xs

  project : (n : N.Nat) {xs ys : Args} (i : N.Nat) → SameLength xs ys →
    E._≡_ (nth i (fieldwise n xs ys)) (select n (nth i xs) (nth i ys))
  project n i same rewrite merged-fields n same with n
  ... | N.zero = E.refl
  ... | N.suc _ = E.refl

-- An enumeration constructor with ordinal o is the odd word 2o + 1
-- (decision 1338). The case chain tests one word at a time with the
-- builtin equality, which holds exactly for the same ordinal. A heap
-- offset is even, so it never equals a constructor word.
module EnumerationWords where
  enumeration-word : N.Nat → N.Nat
  enumeration-word o = N.suc (N._+_ o o)

  tests-ordinal : (a b : N.Nat) →
    E._≡_ (N._==_ (enumeration-word a) (enumeration-word b)) (N._==_ a b)
  tests-ordinal N.zero N.zero = E.refl
  tests-ordinal N.zero (N.suc b) = E.refl
  tests-ordinal (N.suc a) N.zero = E.refl
  tests-ordinal (N.suc a) (N.suc b)
    rewrite shift a a | shift b b = tests-ordinal a b

  even-word : N.Nat → N.Nat
  even-word k = N._+_ k k

  odd-even : (o k : N.Nat) →
    E._≡_ (N._==_ (enumeration-word o) (even-word k)) B.false
  odd-even N.zero N.zero = E.refl
  odd-even N.zero (N.suc k) rewrite shift k k = E.refl
  odd-even (N.suc o) N.zero = E.refl
  odd-even (N.suc o) (N.suc k) rewrite shift o o | shift k k = odd-even o k

-- A successor arm binds k with suc k equal to its scrutinee. A live
-- step binds its index with a successor at most the input. Reading
-- that operand for a source suc k drops a check that cannot fail.
module ExactSuccessor where
  checked : N.Nat → N.Nat → Trace
  checked limit k = guard B.false (N._<_ limit (N.suc k)) (result (N.suc k))

  reuse : {k n limit : N.Nat} → AtMost (N.suc k) n → AtMost n limit →
    E._≡_ (reference (checked limit k)) (represented (N.suc k))
  reuse fits bound rewrite LiveIndex.no-overflow fits bound = E.refl

  exact : (n : N.Nat) → AtMost n n
  exact N.zero = none
  exact (N.suc n) = more (exact n)

  scrutinee : (k limit : N.Nat) → AtMost (N.suc k) limit →
    E._≡_ (reference (checked limit (predecessor (N.suc k))))
          (represented (N.suc k))
  scrutinee k _ bound = reuse (exact (N.suc k)) bound

  -- The rolling step reads suc k and suc (suc k) from its two indices.
  rolling : (left k limit : N.Nat) →
    AtMost (N.suc (N._+_ (N.suc left) k)) limit →
    E._≡_ (reference (checked limit (N.suc k))) (represented (N.suc (N.suc k)))
  rolling left k limit bound with LiveIndex.rolling-recent left k
  ... | LiveIndex.both-fit _ second = reuse second bound

-- Division by a literal. The checker verifies the defining equations of
-- div-helper and mod-helper. The machine divides by suc m and returns a
-- Euclidean quotient and remainder. With n ∸ j = suc r both helpers run
-- j + 1 steps to reach r at the divisor and then count whole divisors.
module Division (quotient remainder : N.Nat → N.Nat → N.Nat)
  (euclid : (r m : N.Nat) →
    E._≡_ (N._+_ (N._*_ (quotient r (N.suc m)) (N.suc m))
                 (remainder r (N.suc m))) r)
  (below : (r m : N.Nat) → AtMost (remainder r (N.suc m)) m) where

  transport : (P : N.Nat → Set) {x y : N.Nat} → E._≡_ x y → P x → P y
  transport _ E.refl p = p

  div-stays : (k m n j : N.Nat) → AtMost n j →
    E._≡_ (N.div-helper k m n j) k
  div-stays _ _ _ _ none = E.refl
  div-stays k m (N.suc n) (N.suc j) (more fits) = div-stays k m n j fits

  div-skip : (k m j r : N.Nat) →
    E._≡_ (N.div-helper k m (N.suc (N._+_ j r)) j)
          (N.div-helper (N.suc k) m r m)
  div-skip _ _ N.zero _ = E.refl
  div-skip k m (N.suc j) r = div-skip k m j r

  -- Each whole divisor adds one to the accumulator.
  div-whole : (k m q r : N.Nat) → AtMost r m →
    E._≡_ (N.div-helper k m (N._+_ (N._*_ q (N.suc m)) r) m) (N._+_ k q)
  div-whole k m N.zero r fits rewrite add-zero k = div-stays k m r m fits
  div-whole k m (N.suc q) r fits
    rewrite associate m (N._*_ q (N.suc m)) r
          | div-skip k m m (N._+_ (N._*_ q (N.suc m)) r)
          | shift k q = div-whole (N.suc k) m q r fits

  mod-stays : (k m n j : N.Nat) → AtMost n j →
    E._≡_ (N.mod-helper k m n j) (N._+_ k n)
  mod-stays k _ _ _ none rewrite add-zero k = E.refl
  mod-stays k m (N.suc n) (N.suc j) (more fits)
    rewrite shift k n = mod-stays (N.suc k) m n j fits

  mod-skip : (k m j r : N.Nat) →
    E._≡_ (N.mod-helper k m (N.suc (N._+_ j r)) j) (N.mod-helper 0 m r m)
  mod-skip _ _ N.zero _ = E.refl
  mod-skip k m (N.suc j) r = mod-skip (N.suc k) m j r

  mod-whole : (m q r : N.Nat) → AtMost r m →
    E._≡_ (N.mod-helper 0 m (N._+_ (N._*_ q (N.suc m)) r) m) r
  mod-whole m N.zero r fits = mod-stays 0 m r m fits
  mod-whole m (N.suc q) r fits
    rewrite associate m (N._*_ q (N.suc m)) r
          | mod-skip 0 m m (N._+_ (N._*_ q (N.suc m)) r) = mod-whole m q r fits

  -- With j = m the lowering divides n directly. The remainder form also
  -- needs a zero accumulator.
  div-direct : (k m n : N.Nat) →
    E._≡_ (N.div-helper k m n m) (N._+_ k (quotient n (N.suc m)))
  div-direct k m n =
    transport (λ x → E._≡_ (N.div-helper k m x m) (N._+_ k (quotient n (N.suc m))))
      (euclid n m)
      (div-whole k m (quotient n (N.suc m)) (remainder n (N.suc m)) (below n m))

  mod-direct : (m n : N.Nat) →
    E._≡_ (N.mod-helper 0 m n m) (remainder n (N.suc m))
  mod-direct m n =
    transport (λ x → E._≡_ (N.mod-helper 0 m x m) (remainder n (N.suc m)))
      (euclid n m)
      (mod-whole m (quotient n (N.suc m)) (remainder n (N.suc m)) (below n m))

  -- The general lowering splits on t = n ∸ j and divides t − 1.
  div-lowered : (k m n j : N.Nat) → N.Nat
  div-lowered k m n j =
    select (N._-_ n j) k
      (N._+_ k (N.suc (quotient (predecessor (N._-_ n j)) (N.suc m))))

  mod-lowered : (k m n j : N.Nat) → N.Nat
  mod-lowered k m n j =
    select (N._-_ n j) (N._+_ k n)
      (remainder (predecessor (N._-_ n j)) (N.suc m))

  div-split : (k m n j : N.Nat) →
    E._≡_ (N.div-helper k m n j) (div-lowered k m n j)
  div-split k m N.zero N.zero = E.refl
  div-split k m N.zero (N.suc j) = E.refl
  div-split k m (N.suc n) N.zero rewrite shift k (quotient n (N.suc m)) =
    div-direct (N.suc k) m n
  div-split k m (N.suc n) (N.suc j) = div-split k m n j

  mod-split : (k m n j : N.Nat) →
    E._≡_ (N.mod-helper k m n j) (mod-lowered k m n j)
  mod-split k m N.zero N.zero rewrite add-zero k = E.refl
  mod-split k m N.zero (N.suc j) rewrite add-zero k = E.refl
  mod-split k m (N.suc n) N.zero = mod-direct m n
  mod-split k m (N.suc n) (N.suc j)
    rewrite shift k n = mod-split (N.suc k) m n j

  -- The quotient never exceeds its dividend, so its successor is an
  -- index sum below the input. Only the addition of k needs a check.
  widen : {a b : N.Nat} (c : N.Nat) → AtMost a b → AtMost a (N._+_ c b)
  widen {b = b} N.zero fits = fits
  widen (N.suc c) fits = step (widen c fits)
    where
      step : {a b : N.Nat} → AtMost a b → AtMost a (N.suc b)
      step none = none
      step (more fits) = more (step fits)

  counted : (m q r : N.Nat) → AtMost q (N._+_ (N._*_ q (N.suc m)) r)
  counted _ N.zero _ = none
  counted m (N.suc q) r rewrite associate m (N._*_ q (N.suc m)) r =
    more (widen m (counted m q r))

  quotient-fits : (r m : N.Nat) → AtMost (quotient r (N.suc m)) r
  quotient-fits r m =
    transport (AtMost (quotient r (N.suc m))) (euclid r m)
      (counted m (quotient r (N.suc m)) (remainder r (N.suc m)))

-- A unary primitive recursion returns a record of two natural words.
-- Each field reads the same previous answer. One backedge installs both.
module RecordFold (base₀ base₁ : Trace)
                  (field₀ field₁ : N.Nat → N.Nat → N.Nat → Trace) where
  data Answer : Set where
    fields : N.Nat → N.Nat → Answer
    fault timeout-hit : Answer

  combine : Outcome → Outcome → Answer
  combine overflow _ = fault
  combine (represented _) overflow = fault
  combine (represented x) (represented y) = fields x y

  step : N.Nat → Answer → Answer
  step k (fields x y) =
    combine (reference (field₀ k x y)) (reference (field₁ k x y))
  step _ fault = fault
  step _ timeout-hit = timeout-hit

  source : N.Nat → Answer
  source N.zero = combine (reference base₀) (reference base₁)
  source (N.suc k) = step k (source k)

  -- Both projections refer to the old words, even if the first
  -- computation changes the word consumed by the second computation.
  update : N.Nat → Answer → Answer
  update k (fields x y) =
    let old = push x (push y empty)
        a = RecordWords.nth 0 old
        b = RecordWords.nth 1 old
    in combine (execute B.false (field₀ k a b)) (execute B.false (field₁ k a b))
  update _ fault = fault
  update _ timeout-hit = timeout-hit

  simultaneous : (k : N.Nat) (old : Answer) → E._≡_ (update k old) (step k old)
  simultaneous k (fields x y)
    rewrite preservation (field₀ k x y) | preservation (field₁ k x y) = E.refl
  simultaneous _ fault = E.refl
  simultaneous _ timeout-hit = E.refl

  -- The first slot carries the shared status and budget. The second
  -- slot is observable only on successful return.
  record SlotsOut (fuel : N.Nat) : Set where
    constructor slots
    field
      first : Run fuel
      second : N.Nat

  encode : {fuel : N.Nat} → Answer → SlotsOut fuel
  encode (fields x y) = slots (end (stopped (represented x))) y
  encode fault = slots (end (stopped overflow)) 0
  encode timeout-hit = slots (end exhausted) 0

  decode : LoopOutcome → N.Nat → Answer
  decode (stopped (represented x)) y = fields x y
  decode (stopped overflow) _ = fault
  decode exhausted _ = timeout-hit

  read : {fuel : N.Nat} → SlotsOut fuel → Answer
  read r = decode (outcome (SlotsOut.first r)) (SlotsOut.second r)

  round-trip : (fuel : N.Nat) (s : Answer) → E._≡_ (read (encode {fuel} s)) s
  round-trip _ (fields _ _) = E.refl
  round-trip _ fault = E.refl
  round-trip _ timeout-hit = E.refl

  pay : {fuel : N.Nat} → SlotsOut fuel → SlotsOut (N.suc fuel)
  pay r = slots (paid (SlotsOut.first r)) (SlotsOut.second r)

  last : Answer → Answer
  last fault = fault
  last _ = timeout-hit

  roll : (fuel left k : N.Nat) → Answer → SlotsOut fuel
  roll _ N.zero _ old = encode old
  roll N.zero (N.suc _) k old = encode (last (update k old))
  roll (N.suc fuel) (N.suc left) k old with update k old
  ... | fault = encode fault
  ... | timeout-hit = encode timeout-hit
  ... | fields x y = pay (roll fuel left (N.suc k) (fields x y))

  seed : Answer
  seed = combine (execute B.false base₀) (execute B.false base₁)

  run : (fuel n : N.Nat) → SlotsOut fuel
  run fuel n = roll fuel n N.zero seed

  stopped-early : (fuel left k : N.Nat) (s : Answer) → E._≡_ (last s) s →
    E._≡_ (read (roll fuel left k s)) s
  stopped-early fuel N.zero _ s _ = round-trip fuel s
  stopped-early _ (N.suc _) _ (fields _ _) ()
  stopped-early N.zero (N.suc _) _ fault _ = E.refl
  stopped-early (N.suc _) (N.suc _) _ fault _ = E.refl
  stopped-early N.zero (N.suc _) _ timeout-hit _ = E.refl
  stopped-early (N.suc _) (N.suc _) _ timeout-hit _ = E.refl

  reenter : (fuel left k : N.Nat) (old : Answer) →
    E._≡_ (read (roll (N.suc fuel) (N.suc left) k old))
           (read (roll fuel left (N.suc k) (step k old)))
  reenter fuel left k old rewrite simultaneous k old with step k old
  ... | fault rewrite stopped-early fuel left (N.suc k) fault E.refl = E.refl
  ... | timeout-hit
    rewrite stopped-early fuel left (N.suc k) timeout-hit E.refl = E.refl
  ... | fields x y = E.refl

  agrees : (fuel left k : N.Nat) → AtMost left fuel →
    E._≡_ (read (roll fuel left k (source k))) (source (N._+_ k left))
  agrees fuel N.zero k none rewrite add-zero k = round-trip fuel (source k)
  agrees (N.suc fuel) (N.suc left) k (more fits)
    rewrite reenter fuel left k (source k) | shift k left =
    agrees fuel left (N.suc k) fits

  preserves : (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (read (run fuel n)) (source n)
  preserves fuel n fits rewrite preservation base₀ | preservation base₁ =
    agrees fuel n N.zero fits

  -- The attempt after the final paid step can still fail in either field.
  short-at : (fuel left k : N.Nat) → AtMost (N.suc fuel) left →
    E._≡_ (read (roll fuel left k (source k)))
           (last (source (N._+_ k (N.suc fuel))))
  short-at N.zero (N.suc _) k (more _)
    rewrite round-trip 0 (last (update k (source k))) | simultaneous k (source k)
          | shift k N.zero | add-zero k = E.refl
  short-at (N.suc fuel) (N.suc left) k (more less)
    rewrite reenter fuel left k (source k) | shift k (N.suc fuel) =
    short-at fuel left (N.suc k) less

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) n →
    E._≡_ (read (run fuel n)) (last (source (N.suc fuel)))
  short fuel n less rewrite preservation base₀ | preservation base₁ =
    short-at fuel n N.zero less

  roll-cost : (fuel left k x y : N.Nat) (old : Answer) →
    E._≡_ (read (roll fuel left k old)) (fields x y) →
    E._≡_ (spent (SlotsOut.first (roll fuel left k old))) left
  roll-cost _ N.zero _ _ _ (fields _ _) _ = E.refl
  roll-cost _ N.zero _ _ _ fault ()
  roll-cost _ N.zero _ _ _ timeout-hit ()
  roll-cost N.zero (N.suc _) k _ _ old ok with update k old | ok
  ... | fields _ _ | ()
  ... | fault | ()
  ... | timeout-hit | ()
  roll-cost (N.suc fuel) (N.suc left) k x y old ok with update k old | ok
  ... | fault | ()
  ... | timeout-hit | ()
  ... | fields a b | good
    rewrite roll-cost fuel left (N.suc k) x y (fields a b) good = E.refl

  cost : (fuel n x y : N.Nat) →
    E._≡_ (read (run fuel n)) (fields x y) →
    E._≡_ (spent (SlotsOut.first (run fuel n))) n
  cost fuel n x y ok =
    roll-cost fuel n N.zero x y seed ok

  shared : (fuel n : N.Nat) →
    let r = SlotsOut.first (run fuel n) in
    E._≡_ (N._+_ (spent r) (remaining r)) fuel
  shared fuel n = accounted (SlotsOut.first (run fuel n))

-- An in-place update of the first word would incorrectly return (3, 3).
swaps-once : E._≡_
  (RecordFold.run (result 2) (result 3)
    (λ _ x y → result y) (λ _ x y → result x) 1 1)
  (RecordFold.slots (paid (end (stopped (represented 3)))) 2)
swaps-once = E.refl

-- A fault in only the second computation wins over a zero budget.
second-overflows : E._≡_
  (RecordFold.run (result 2) (result 3)
    (λ _ x y → result y) (λ _ x y → bad-seed) 0 1)
  (RecordFold.slots (end (stopped overflow)) 0)
second-overflows = E.refl
