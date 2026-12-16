{-# OPTIONS --safe --without-K #-}

module projection_inputs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import glue_opening using (Slot; first; next; read; bind; selected)

-- The only reusable facts are the global index and last-meta slot.
-- A hot entry can only be installed at its decoded slot. A hint names
-- a slot in the current table, so it survives arbitrary replacement.
module Routing (Head : Set) (same : (s h : Head) → Maybe (s ≡ h)) where
  data Target : Set where
    target : Nat → Slot 32 → Target

  module Table (decode : Head → Maybe Target) where
    data Entry (k : Slot 32) : Set where
      other : Entry k
      hot : (s : Head) (id : Nat) → decode s ≡ just (target id k) → Entry k

    module Lookup (current : (k : Slot 32) → Entry k) where
      route : List (Slot 32) → Head → Maybe Target
      route [] h = decode h
      route (k ∷ ks) h with current k
      ... | other = route ks h
      ... | hot s id _ with same s h
      ...   | nothing = route ks h
      ...   | just _ = just (target id k)

      preserves : ∀ hints h → route hints h ≡ decode h
      preserves [] h = refl
      preserves (k ∷ ks) h with current k
      ... | other = preserves ks h
      ... | hot s id eq with same s h
      ...   | nothing = preserves ks h
      ...   | just refl = reverse eq
        where
        reverse : ∀ {x y : Maybe Target} → x ≡ y → y ≡ x
        reverse refl = refl

-- The field consumes only the record. Read-only guards have established
-- that each other operand either constructs an unused value without
-- spending fuel or runs a live operation on one or two ready slots.
-- Duplicate the slot for a unary operation. The continuation restores
-- the caller's depth. State can include fuel, observations and caches.
module Schedule (State Outcome : Set) (depth-error : State → Outcome)
                (project : Nat → State → Outcome) where

  Step = State → Outcome
  Action = Nat → Nat → Nat → Step → Step

  data Input : Set where
    pure : Input
    live : ∀ {n} → (Slot n → Nat) → Slot n → Slot n → Action → Input

  -- The ordinary evaluator enters each input, then the field. The
  -- field operation includes its tick, projection and any failure.
  ordinary : List Input → Nat → Step
  ordinary _ zero = depth-error
  ordinary [] (suc d) = project d
  ordinary (pure ∷ xs) (suc d) = ordinary xs (suc d)
  ordinary (live {n} env i j f ∷ xs) (suc d) =
    let cells = bind n env
    in f (read cells i) (read cells j) d (ordinary xs (suc d))

  direct : List Input → Nat → Step
  direct (pure ∷ xs) d = direct xs d
  direct [] zero = depth-error
  direct [] (suc d) = project d
  direct (live _ _ _ _ ∷ _) zero = depth-error
  direct (live env i j f ∷ xs) (suc d) =
    f (env i) (env j) d (direct xs (suc d))

  preserves : ∀ xs d → ordinary xs d ≡ direct xs d
  preserves [] zero = refl
  preserves [] (suc d) = refl
  preserves (pure ∷ xs) zero = preserves xs zero
  preserves (pure ∷ xs) (suc d) = preserves xs (suc d)
  preserves (live _ _ _ _ ∷ _) zero = refl
  preserves (live env i j f ∷ xs) (suc d)
    rewrite selected env i | selected env j | preserves xs (suc d) = refl

  -- A checked variable closure consumes an input frame and a lambda
  -- frame. A capture can fail or update state. On return it restores
  -- the available depth, so the next capture starts at the same depth.
  module Calls (lambda-error : Step) where
    Capture = Nat → Step → Step

    enter : Capture → Nat → Step → Step
    enter _ zero _ = depth-error
    enter _ (suc zero) _ = lambda-error
    enter read-slot (suc (suc d)) k = read-slot d k

    separate : Capture → Capture → Nat → Step
    separate r l d = enter r d (enter l d (ordinary [] d))

    grouped : Capture → Capture → Nat → Step
    grouped r l d = enter (λ room k → r room (l room k)) d (direct [] d)

    preserves-calls : ∀ r l d → separate r l d ≡ grouped r l d
    preserves-calls r l zero = refl
    preserves-calls r l (suc zero) = refl
    preserves-calls r l (suc (suc d)) = refl

  -- Physical identity of the two bare rigid operands makes the
  -- comparison free. Under this hypothesis the two repeated maxima
  -- are pure inputs. Only the field still needs a depth check.
  preserves-maxima : ∀ d →
    ordinary (pure ∷ pure ∷ pure ∷ pure ∷ []) d ≡ direct [] d
  preserves-maxima d = preserves (pure ∷ pure ∷ pure ∷ pure ∷ []) d

-- The enclosing lambda is already entered. Assume an interior point,
-- a four-bind selector, a free level maximum and ready variable captures.
-- The tick continuation may fail and observes the remaining depth.
-- The field consumes the selected record and pays its own tick.
module Body (State Outcome : Set) (depth-error lambda-error : State → Outcome)
            (tick : Nat → (State → Outcome) → State → Outcome)
            (project : Nat → Nat → State → Outcome) where

  module Inputs (receiver : Nat) where
    module S = Schedule State Outcome depth-error (project receiver)
    module C = S.Calls lambda-error

    ready : C.Capture
    ready _ k = k

    ordinary : Nat → S.Step
    ordinary d =
      C.enter ready d (C.enter ready d (S.ordinary (S.pure ∷ S.pure ∷ []) d))

    direct : Nat → S.Step
    direct d = C.enter ready d (S.direct [] d)

    preserves : ∀ d → ordinary d ≡ direct d
    preserves zero = refl
    preserves (suc zero) = refl
    preserves (suc (suc d)) = refl

  -- Binding the new point puts the latest saved operand in slot one.
  ordinary : (Slot 4 → Nat) → Nat → State → Outcome
  ordinary env zero = tick zero depth-error
  ordinary env (suc d) =
    tick (suc d) (tick d (Inputs.ordinary (read (bind 4 env) (next first)) (suc d)))

  direct : (Slot 4 → Nat) → Nat → State → Outcome
  direct env zero = tick zero depth-error
  direct env (suc d) =
    tick (suc d) (tick d (Inputs.direct (env (next first)) (suc d)))

  preserves : ∀ env d → ordinary env d ≡ direct env d
  preserves env zero = refl
  preserves env (suc d)
    rewrite Inputs.preserves (env (next first)) (suc d) = refl

  -- A scope hint can route to the guard even after eviction. Only a
  -- successful current check supplies the selector premises. A miss
  -- takes the original entry, including its depth check.
  module Entry (Closure : Set) (run : Closure → Nat → State → Outcome) where
    data Offer (c : Closure) : Set where
      skip : Offer c
      checked : (env : Slot 4 → Nat) →
                (∀ d → run c d ≡ ordinary env d) → Offer c

    reference : Closure → Nat → State → Outcome
    reference c zero = depth-error
    reference c (suc d) = run c d

    dispatch : ∀ c → Offer c → Nat → State → Outcome
    dispatch c skip room = reference c room
    dispatch c (checked env sound) zero = depth-error
    dispatch c (checked env sound) (suc d) = direct env d

    preserves-entry : ∀ c offer room →
      reference c room ≡ dispatch c offer room
    preserves-entry c skip room = refl
    preserves-entry c (checked env sound) zero = refl
    preserves-entry c (checked env sound) (suc d)
      rewrite sound d = preserves env d
