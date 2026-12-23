{-# OPTIONS --safe --without-K #-}

module display_targets where

open import Agda.Builtin.Nat using (Nat)

data Empty : Set where

-- A helper display can point to a later definition. Model the additional
-- graph check on resolved names, without assuming any declaration order.
module Insertion (Edge : Nat → Nat → Set) (source target : Nat) where
  data Walk (R : Nat → Nat → Set) : Nat → Nat → Set where
    stay : ∀ {x} → Walk R x x
    step : ∀ {x y z} → R x y → Walk R y z → Walk R x z

  join : ∀ {x y z} → Walk Edge x y → Walk Edge y z → Walk Edge x z
  join stay q = q
  join (step e p) q = step e (join p q)

  data Added : Nat → Nat → Set where
    old : ∀ {x y} → Edge x y → Added x y
    new : Added source target

  -- If the new edge is used, retain the old prefix before its first use
  -- and the old suffix after its last use.
  data Route (x y : Nat) : Set where
    previous : Walk Edge x y → Route x y
    crossing : Walk Edge x source → Walk Edge target y → Route x y

  split : ∀ {x y} → Walk Added x y → Route x y
  split stay = previous stay
  split (step (old e) p) with split p
  ... | previous q = previous (step e q)
  ... | crossing a b = crossing (step e a) b
  split (step new p) with split p
  ... | previous q = crossing stay q
  ... | crossing a b = crossing stay b

  Acyclic : (Nat → Nat → Set) → Set
  Acyclic R = ∀ {x y} → R x y → Walk R y x → Empty

  preserve : Acyclic Edge → (Walk Edge target source → Empty) → Acyclic Added
  preserve acyclic absent (old e) p with split p
  ... | previous q = acyclic e q
  ... | crossing a b = absent (join b (step e a))
  preserve acyclic absent new p with split p
  ... | previous q = absent q
  ... | crossing a b = absent a
