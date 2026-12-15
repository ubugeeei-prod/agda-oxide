{-# OPTIONS --safe --without-K #-}

module glue_opening where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import glue using (Outcome; spend)

-- A solved meta projects one of the arguments in a full spine. Slot
-- zero is the fresh point. Higher slots name the captured operands.
data Slot : Nat → Set where
  first : ∀ {n} → Slot (suc n)
  next : ∀ {n} → Slot n → Slot (suc n)

data Cells : Nat → Set where
  empty : Cells zero
  push : ∀ {n} → Nat → Cells n → Cells (suc n)

read : ∀ {n} → Cells n → Slot n → Nat
read (push x xs) first = x
read (push x xs) (next i) = read xs i

-- Collecting the full application and binding its arguments puts
-- the cells back in de Bruijn order.
bind : (n : Nat) → (Slot n → Nat) → Cells n
bind zero env = empty
bind (suc n) env = push (env first) (bind n (λ i → env (next i)))

selected : ∀ {n} (env : Slot n → Nat) (i : Slot n) →
           read (bind n env) i ≡ env i
selected env first = refl
selected env (next i) = selected (λ k → env (next k)) i

-- The path body is a live continuation of the three surplus operands.
-- Its state includes bound caches. It may return a blocked value or
-- exhaust the remaining fuel. No hypothesis relates two different runs.
module Path {n : Nat} {State : Set}
            (x y witness : Slot (suc n))
            (resume : Nat → Nat → Nat → State → Nat → Outcome) where

  ordinary : (Slot (suc n) → Nat) → State → Nat → Outcome
  ordinary env s fuel =
    let args = bind (suc n) env in
    spend 1 fuel (resume (read args x) (read args y) (env witness) s)

  direct : (Slot (suc n) → Nat) → State → Nat → Outcome
  direct env s fuel =
    spend 1 fuel (resume (env x) (env y) (env witness) s)

  preserves : ∀ env s fuel → ordinary env s fuel ≡ direct env s fuel
  preserves env s fuel rewrite selected env x | selected env y = refl
