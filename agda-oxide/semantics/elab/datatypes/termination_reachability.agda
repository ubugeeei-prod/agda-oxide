{-# OPTIONS --safe --without-K #-}

module termination_reachability where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

data Definition : Set where
  earlier member : Definition

data Term (n : ℕ) : Set where
  var : Fin n → Term n
  def : Definition → Term n
  app : Term n → Term n → Term n

-- A walk that ran to its end without meeting a member.
data Independent {n : ℕ} : Term n → Set where
  var : ∀ {index} → Independent (var index)
  def : Independent (def earlier)
  app : ∀ {fn argument} →
    Independent fn → Independent argument → Independent (app fn argument)

Environment : ℕ → ℕ → Set
Environment n m = Fin n → Term m

instantiate : ∀ {n m} → Environment n m → Term n → Term m
instantiate values (var index) = values index
instantiate values (def id) = def id
instantiate values (app fn argument) =
  app (instantiate values fn) (instantiate values argument)

-- A closure is independent when its values and its body are, so the walk can
-- read them apart, without substituting.
closure : ∀ {n m} {values : Environment n m} {body} →
  (∀ index → Independent (values index)) → Independent body →
  Independent (instantiate values body)
closure values (var {index}) = values index
closure values def = def
closure values (app fn argument) =
  app (closure values fn) (closure values argument)

-- One value that reaches a member only makes the closure suspect: the body
-- may never use it. The caller then reads the instantiated term.
unused : Independent {1} (instantiate {1} (λ _ → def member) (def earlier))
unused = def
