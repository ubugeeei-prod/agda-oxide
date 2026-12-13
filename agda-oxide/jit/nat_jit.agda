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
