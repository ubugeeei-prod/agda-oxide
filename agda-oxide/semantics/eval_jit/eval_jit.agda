{-# OPTIONS --safe --without-K #-}

module eval_jit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)

-- One invocation fixes the current environment. State includes the
-- resource budgets. Failure carries the state at the point of failure.
module Application (Value Syntax State Failure : Set) where
  data Result (A : Set) : Set where
    ok : A → State → Result A
    stop : Failure → State → Result A

  data Input : Set where
    slot : Nat → Input
    residual : Syntax → Input

  Stack = Result (List Value)

  module Run (lookup : Nat → Value)
             (evaluate : Syntax → State → Result Value)
             (finish : Stack → Result Value) where
    push : Input → Stack → Stack
    push i (stop why s) = stop why s
    push (slot k) (ok xs s) = ok (lookup k ∷ xs) s
    push (residual t) (ok xs s) with evaluate t s
    ... | ok x s′ = ok (x ∷ xs) s′
    ... | stop why s′ = stop why s′

    -- The evaluator traverses the application from its last operand.
    collect : List Input → Stack → Stack
    collect [] r = r
    collect (i ∷ rest) r = push i (collect rest r)

    -- The generated bindings execute in text order, pushing at the front.
    compile : List Input → List Input → List Input
    compile [] k = k
    compile (i ∷ rest) k = compile rest (i ∷ k)

    execute : List Input → Stack → Stack
    execute [] r = r
    execute (i ∷ code) r = execute code (push i r)

    order : ∀ inputs tail r →
            execute (compile inputs tail) r ≡ execute tail (collect inputs r)
    order [] k r = refl
    order (x ∷ xs) k r = order xs (x ∷ k) r

    dispatch : Bool → List Input → State → Result Value
    dispatch false args s = finish (collect args (ok [] s))
    dispatch true args s = finish (execute (compile args []) (ok [] s))

    -- The same final operation receives identical arguments and state
    -- on a hit or a miss. This models the ordering contract only.
    agrees : ∀ guard args s →
             dispatch guard args s ≡ finish (collect args (ok [] s))
    agrees false args s = refl
    agrees true args s rewrite order args [] (ok [] s) = refl
