{-# OPTIONS --safe --without-K #-}

module instances_ranking where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- Values are closed levels or metavariables, read in an assignment.
data Value : Set where
  known : ℕ → Value
  meta : ℕ → Value

read : (ℕ → ℕ) → Value → ℕ
read σ (known n) = n
read σ (meta m) = σ m

record Equation : Set where
  constructor equation
  field left right : Value

data Solved (σ : ℕ → ℕ) : List Equation → Set where
  done : Solved σ []
  step : ∀ {l r es} → read σ l ≡ read σ r → Solved σ es →
         Solved σ (equation l r ∷ es)

-- A prefix of reflexive equations between the same rigid variables can be
-- ignored: every assignment that solves the rest solves the whole queue.
data Skipped : List Equation → List Equation → Set where
  stop : ∀ {es} → Skipped es es
  skip : ∀ {v es rest} → Skipped es rest → Skipped (equation v v ∷ es) rest

complete : ∀ {σ es rest} → Skipped es rest → Solved σ rest → Solved σ es
complete stop solved = solved
complete (skip skipped) solved = step refl (complete skipped solved)

sound : ∀ {σ es rest} → Skipped es rest → Solved σ es → Solved σ rest
sound stop solved = solved
sound (skip skipped) (step _ solved) = sound skipped solved
