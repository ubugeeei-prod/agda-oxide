{-# OPTIONS --safe --without-K #-}

module display_forms where

open import Agda.Builtin.Nat using (Nat; zero; suc)

-- The original restricted forms use this order. An alias may print as a
-- postulate, a postulate may print as an ordinary function, and ordinary
-- application displays move to earlier definitions.
data Empty : Set where

data Earlier : Nat → Nat → Set where
  first : ∀ {n} → Earlier zero (suc n)
  next : ∀ {m n} → Earlier m n → Earlier (suc m) (suc n)

compose : ∀ {i j k} → Earlier i j → Earlier j k → Earlier i k
compose first (next q) = first
compose (next p) (next q) = next (compose p q)

strict : ∀ {n} → Earlier n n → Empty
strict (next p) = strict p

data Head : Set where
  alias symbol : Head
  function : Nat → Head

-- Include the two-step path from an alias to an ordinary function.
data Reaches : Head → Head → Set where
  expand : Reaches alias symbol
  display : ∀ {n} → Reaches symbol (function n)
  indirect : ∀ {n} → Reaches alias (function n)
  call : ∀ {m n} → Earlier m n → Reaches (function n) (function m)

chain : ∀ {a b c} → Reaches a b → Reaches b c → Reaches a c
chain expand display = indirect
chain display (call q) = display
chain indirect (call q) = indirect
chain (call p) (call q) = call (compose q p)

no-cycle : ∀ {a} → Reaches a a → Empty
no-cycle (call p) = strict p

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
