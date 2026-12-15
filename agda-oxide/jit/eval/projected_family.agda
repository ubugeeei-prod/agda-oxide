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

  -- A datatype spine has two level arguments, one rigid projection
  -- (receiver and field), and a relation. A field name represents the
  -- pair of its index and global projection identifier.
  module Version (head parameter receiver projection : Nat) (right : Relation)
                 (compare : Value → Value → State → Nat → Outcome) where

    materialize : Value
    materialize = family head parameter parameter receiver projection right

    ordinary : Opening → Outcome
    ordinary (failed error) = error
    ordinary (opened x s n) = compare x materialize s n

    -- The driver calls the same projection rule as conversion, with
    -- all rigid parameters checked on the current left opening.
    data Exit : Opening → Set where
      resume : ∀ {o} → Exit o
      fuse : ∀ {left s n} → related left right ≡ true →
             Exit (opened (family head parameter parameter receiver projection left)
                          s (suc n))

    run : (o : Opening) → Exit o → Outcome
    run (failed error) resume = error
    run (opened x s n) resume = compare x materialize s n
    run (opened _ s n) (fuse _) = step s n

    -- The guarded right opening costs no fuel. The hypothesis states
    -- precisely which conversion rule the implementation must supply.
    Preserves : Set
    Preserves =
      ∀ left s n → related left right ≡ true →
        compare (family head parameter parameter receiver projection left)
                materialize s (suc n) ≡ done s n

    agrees : Preserves → (o : Opening) → (e : Exit o) →
             ordinary o ≡ run o e
    agrees rule (failed error) resume = refl
    agrees rule (opened x s n) resume = refl
    agrees rule (opened _ s (suc n)) (fuse {left} evidence) =
      rule left s n evidence
