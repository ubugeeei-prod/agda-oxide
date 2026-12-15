{-# OPTIONS --safe --without-K #-}

module display_forms where

open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A model of the order on display targets. An alias may print as a
-- postulate, a postulate may print as an ordinary function, and calls
-- between ordinary functions may only move to earlier definitions.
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
