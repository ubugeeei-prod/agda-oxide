{-# OPTIONS --safe --without-K #-}

module relation_probes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)

-- The operations that a probe follows, on values that it does not inspect.
data Tactic (Value : Set) : Set where
  return : Value → Tactic Value
  bind : Tactic Value → (Value → Tactic Value) → Tactic Value
  block : (meta : ℕ) → Tactic Value
  other : Tactic Value

module _ {Value : Set} where

  Stack : Set
  Stack = List (Value → Tactic Value)

  -- How the tactic blocks, with the rest of it on a stack.
  data Blocks (meta : ℕ) : Tactic Value → Stack → Set where
    here : ∀ {stack} → Blocks meta (block meta) stack
    into : ∀ {first next stack} →
      Blocks meta first (next ∷ stack) → Blocks meta (bind first next) stack
    after : ∀ {value next stack} →
      Blocks meta (next value) stack → Blocks meta (return value) (next ∷ stack)

  probe : ℕ → ℕ → Tactic Value → Stack → Bool
  probe target zero program stack = false
  probe target (suc fuel) (return value) [] = false
  probe target (suc fuel) (return value) (next ∷ stack) =
    probe target fuel (next value) stack
  probe target (suc fuel) (bind first next) stack =
    probe target fuel first (next ∷ stack)
  probe target (suc fuel) (block meta) stack = meta == target
  probe target (suc fuel) other stack = false

  equal : ∀ m n → (m == n) ≡ true → m ≡ n
  equal zero zero _ = refl
  equal (suc m) (suc n) same rewrite equal m n same = refl

  -- A positive answer means that the tactic does block on the target.
  -- Running out of fuel only gives a negative one.
  sound : ∀ target fuel program stack →
    probe target fuel program stack ≡ true → Blocks target program stack
  sound target (suc fuel) (return value) (next ∷ stack) yes =
    after (sound target fuel (next value) stack yes)
  sound target (suc fuel) (bind first next) stack yes =
    into (sound target fuel first (next ∷ stack) yes)
  sound target (suc fuel) (block meta) stack yes
    rewrite equal meta target yes = here
