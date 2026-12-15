{-# OPTIONS --safe --without-K #-}

module nat_jit_plan where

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
