{-# OPTIONS --safe --without-K #-}

module termination_components where

-- Functions related by a chain of calls. Two are in one component when each
-- reaches the other.
module Components {Function : Set} (Calls : Function → Function → Set) where
  data Reaches : Function → Function → Set where
    here : ∀ {f} → Reaches f f
    call : ∀ {f g h} → Calls f g → Reaches g h → Reaches f h

  reaches-trans : ∀ {f g h} → Reaches f g → Reaches g h → Reaches f h
  reaches-trans here q = q
  reaches-trans (call c p) q = call c (reaches-trans p q)

  record Connected (f g : Function) : Set where
    constructor connected
    field
      forward : Reaches f g
      backward : Reaches g f

  reflexive : ∀ {f} → Connected f f
  reflexive = connected here here

  symmetric : ∀ {f g} → Connected f g → Connected g f
  symmetric (connected p q) = connected q p

  -- The components partition the group, so one root can name each.
  transitive : ∀ {f g h} → Connected f g → Connected g h → Connected f h
  transitive (connected p q) (connected r s) =
    connected (reaches-trans p r) (reaches-trans s q)

  -- A call on a cycle stays inside a component. The calls that leave it
  -- cannot be part of an infinite chain through the caller.
  cycle-stays-inside : ∀ {f g} → Calls f g → Reaches g f → Connected f g
  cycle-stays-inside c back = connected (call c here) back
