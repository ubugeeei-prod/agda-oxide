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

  -- In a slot-only chain the fresh environment copies the values read
  -- from the caller. No body can capture the copied cells. Application
  -- receives the same state and may fail before the next function runs.
  module Slots (lookup copied : Nat → Value)
               (same : ∀ i → lookup i ≡ copied i)
               (apply : Value → Value → State → Result Value) where
    invoke : Value → Result Value → Result Value
    invoke f (stop why s) = stop why s
    invoke f (ok x s) = apply f x s

    ordinary : List Nat → Nat → State → Result Value
    ordinary [] x s = ok (copied x) s
    ordinary (f ∷ fs) x s = invoke (copied f) (ordinary fs x s)

    -- Function slots in the source are outermost first. Execute the
    -- generated bindings in the other direction, then the site's head.
    reverse : List Nat → List Nat → List Nat
    reverse [] tail = tail
    reverse (f ∷ fs) tail = reverse fs (f ∷ tail)

    run : List Nat → Result Value → Result Value
    run [] r = r
    run (f ∷ fs) r = run fs (invoke (lookup f) r)

    order : ∀ fs tail x s →
            run (reverse fs tail) (ok (lookup x) s) ≡
            run tail (ordinary fs x s)
    order [] tail x s rewrite same x = refl
    order (f ∷ fs) tail x s
      rewrite order fs (f ∷ tail) x s | same f = refl

    site : ∀ f fs x s →
           run (reverse fs (f ∷ [])) (ok (lookup x) s) ≡
           ordinary (f ∷ fs) x s
    site f fs x s = order (f ∷ fs) [] x s

  -- Classify the live outer closure. Its depth check and any capture
  -- lookup remain part of the continuation, including their failures.
  module Edge (enter : Value → State → Result Value)
              (capture : State → Result Value)
              (apply : Value → State → Result Value) where
    data Consumer : Set where
      identity constant other : Consumer

    -- A pure producer returns a slot value or extends a neutral spine
    -- without changing state. The second form can block or exhaust.
    data Producer : Set where
      pure : Value → Producer
      call : (State → Result Value) → Producer

    produce : Producer → State → Result Value
    produce (pure x) s = ok x s
    produce (call f) s = f s

    continue : Consumer → Result Value → Result Value
    continue c (stop why s) = stop why s
    continue identity (ok x s) = enter x s
    continue constant (ok x s) = capture s
    continue other (ok x s) = apply x s

    forward : Result Value → Result Value
    forward (stop why s) = stop why s
    forward (ok x s) = enter x s

    version : Bool → Consumer → Producer → State → Result Value
    version true identity p s = forward (produce p s)
    version false constant (pure x) s = capture s
    version _ c p s = continue c (produce p s)

    forwards : ∀ r → forward r ≡ continue identity r
    forwards (stop why s) = refl
    forwards (ok x s) = refl

    agrees : ∀ v c p s → version v c p s ≡ continue c (produce p s)
    agrees true identity p s = forwards (produce p s)
    agrees true constant p s = refl
    agrees true other p s = refl
    agrees false identity p s = refl
    agrees false constant (pure x) s = refl
    agrees false constant (call f) s = refl
    agrees false other p s = refl
