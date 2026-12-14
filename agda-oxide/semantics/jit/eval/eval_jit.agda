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

  -- Sites supply their own residual syntax to the shared schedule.
  data Instruction : Set where
    variable-at : Nat → Instruction
    operand-at : Nat → Instruction

  read : (Nat → Syntax) → Instruction → Input
  read table (variable-at k) = slot k
  read table (operand-at k) = residual (table k)

  resolve : (Nat → Syntax) → List Instruction → List Input
  resolve table [] = []
  resolve table (i ∷ rest) = read table i ∷ resolve table rest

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
    compile : ∀ {A : Set} → List A → List A → List A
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

    -- Resolving a site's operands after compilation gives the same arguments
    -- and state as evaluating its own resolved application. The table is
    -- total on referenced indices. Slot bounds are checked separately.
    commute : ∀ table code tail →
              resolve table (compile code tail) ≡
              compile (resolve table code) (resolve table tail)
    commute table [] tail = refl
    commute table (x ∷ xs) tail = commute table xs (x ∷ tail)

    shared : ∀ table code s →
             finish (execute (resolve table (compile code [])) (ok [] s)) ≡
             finish (collect (resolve table code) (ok [] s))
    shared table code s rewrite commute table code []
                              | order (resolve table code) [] (ok [] s) = refl
