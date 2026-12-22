{-# OPTIONS --safe --without-K #-}

module eval_abstractions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A value read back over one local. The local comes first and every other
-- level of the context is captured in a slot after it.
data Term : Set where
  local : Term
  captured : ℕ → Term
  apply : Term → Term → Term

module Model (Value : Set) (_·_ : Value → Value → Value) where

  eval : Term → Value → (ℕ → Value) → Value
  eval local x env = x
  eval (captured slot) x env = env slot
  eval (apply f a) x env = eval f x env · eval a x env

  -- A value together with a term that denotes it at the fresh local.
  data Reads (x : Value) (env : ℕ → Value) : Value → Term → Set where
    here : Reads x env x local
    outer : ∀ slot → Reads x env (env slot) (captured slot)
    both : ∀ {f a s t} → Reads x env f s → Reads x env a t →
      Reads x env (f · a) (apply s t)

  cong₂ : ∀ {a b c d : Value} → a ≡ b → c ≡ d → a · c ≡ b · d
  cong₂ refl refl = refl

  -- The closure returns the matched value at the local, so the pattern
  -- instantiated with the solution is the value that was matched.
  sound : ∀ {x env v t} → Reads x env v t → eval t x env ≡ v
  sound here = refl
  sound (outer slot) = refl
  sound (both f a) = cong₂ (sound f) (sound a)
