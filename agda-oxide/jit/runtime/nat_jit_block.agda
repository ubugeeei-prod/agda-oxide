{-# OPTIONS --safe --without-K #-}

module nat_jit_block where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A block keeps two flags: whether anything failed, and whether the first
-- failure was running out of arena. The second decides the status that a
-- failed call returns, so it must name the first failure alone.
data Event : Set where
  passes overflows exhausts : Event

or and : Bool → Bool → Bool
or true _ = true
or false b = b
and true b = b
and false _ = false

not : Bool → Bool
not true = false
not false = true

record Flags : Set where
  constructor flags
  field
    failed memory : Bool

step : Event → Flags → Flags
step passes state = state
step overflows (flags failed memory) = flags true memory
step exhausts (flags failed memory) =
  flags true (or memory (and true (not failed)))

run : List Event → Flags → Flags
run [] state = state
run (event ∷ events) state = run events (step event state)

-- The specification scans for the first failure.
first : List Event → Flags
first [] = flags false false
first (passes ∷ events) = first events
first (overflows ∷ _) = flags true false
first (exhausts ∷ _) = flags true true

settled : ∀ events memory → run events (flags true memory) ≡ flags true memory
settled [] memory = refl
settled (passes ∷ events) memory = settled events memory
settled (overflows ∷ events) memory = settled events memory
settled (exhausts ∷ events) true = settled events true
settled (exhausts ∷ events) false = settled events false

names-first-failure : ∀ events → run events (flags false false) ≡ first events
names-first-failure [] = refl
names-first-failure (passes ∷ events) = names-first-failure events
names-first-failure (overflows ∷ events) = settled events false
names-first-failure (exhausts ∷ events) = settled events true
