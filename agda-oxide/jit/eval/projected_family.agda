{-# OPTIONS --safe --without-K #-}

module projected_family where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Work in a stable inspection with room for one opening. A name denotes
-- a live projected relation, including its actual captures. Replay and
-- the rest of the checker's state travel with the remaining fuel.
module Inspection (State Relation Other : Set)
                  (related : Relation → Relation → Bool) where

  data Value : Set where
    family : Nat → Nat → Nat → Nat → Nat → Relation → Value
    other : Other → Value

  data Outcome : Set where
    done mismatch stopped : State → Nat → Outcome

  data Opening : Set where
    opened : Value → State → Nat → Opening
    failed : Outcome → Opening

  step : State → Nat → Outcome
  step s zero = stopped s zero
  step s (suc n) = done s n

  data Side : Set where
    deferLeft deferRight : Side

  -- A deferred opening is inert. Both callbacks still consume the
  -- original left operand first, even when the right was opened first.
  ordered : {A B : Set} → Side → (A → A → B) → A → A → B
  ordered deferLeft  f live deferred = f deferred live
  ordered deferRight f live deferred = f live deferred

  -- A datatype spine has two level arguments, one rigid projection
  -- (receiver and field), and a relation. A field name represents the
  -- pair of its index and global projection identifier.
  module Version (side : Side) (head parameter receiver projection : Nat)
                 (deferred : Relation)
                 (compare : Value → Value → State → Nat → Outcome) where

    materialize : Value
    materialize = family head parameter parameter receiver projection deferred

    ordinary : Opening → Outcome
    ordinary (failed error) = error
    ordinary (opened x s n) = ordered side compare x materialize s n

    -- The driver calls the same projection rule as conversion, with
    -- all rigid parameters checked on the current live opening.
    data Exit : Opening → Set where
      resume : ∀ {o} → Exit o
      fuse : ∀ {live s n} → ordered side related live deferred ≡ true →
             Exit (opened (family head parameter parameter receiver projection live)
                          s (suc n))

    run : (o : Opening) → Exit o → Outcome
    run (failed error) resume = error
    run (opened x s n) resume = ordered side compare x materialize s n
    run (opened _ s n) (fuse _) = step s n

    -- The deferred opening costs no fuel. The hypothesis states
    -- precisely which conversion rule the implementation must supply.
    Preserves : Set
    Preserves =
      ∀ live s n → ordered side related live deferred ≡ true →
        ordered side compare
          (family head parameter parameter receiver projection live)
          materialize s (suc n) ≡ done s n

    agrees : Preserves → (o : Opening) → (e : Exit o) →
             ordinary o ≡ run o e
    agrees rule (failed error) resume = refl
    agrees rule (opened x s n) resume = refl
    agrees rule (opened _ s (suc n)) (fuse {live} evidence) =
      rule live s n evidence
