{-# OPTIONS --safe --without-K #-}

module unify_transport where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import unify_spines using (module SpineReplay)

-- A key contains the level and the retry context, plus two ordered inputs.
-- A query to the mode is recorded by SpineReplay. Reading the argument
-- depth is a separate dependency, even when the observed depth is zero.
module Transport (State Context Value : Set) where
  module R = SpineReplay State
  open R using (Walk; branch; inspect; run; independent)

  data Read : Set where
    fixed : Walk → Read
    depends : (ℕ → Walk) → Read

  at : Read → ℕ → Walk
  at (fixed w) _ = w
  at (depends f) d = f d

  data Complete : Read → Set where
    quiet : ∀ {w} → inspect w ≡ just true → Complete (fixed w)

  module Reuse (base : Context → Value → Value → Read) where
    -- The state includes the solution store at the base. Agreement of
    -- the two input graphs is required in the original orientation.
    transfer : ∀ {c l r c′ l′ r′} → c ≡ c′ → l ≡ l′ → r ≡ r′ →
               Complete (base c l r) → ∀ d m s →
               run m (at (base c′ l′ r′) d) s ≡ just s
    transfer {c} {l} {r} refl refl refl proof d m s with base c l r
    ... | fixed w with proof
    ...   | quiet ok = independent m w s true ok

    -- All prefix operations precede the lookup. Failure in the universe,
    -- family or face must take the original failure branch. A success
    -- supplies the actual state at the base comparison.
    prefix : ∀ pre yes no s {c l r} d →
             Complete (base c l r) →
             run false (branch pre (branch (at (base c l r) d) yes no) no) s ≡
             run false (branch pre yes no) s
    prefix pre yes no s {c} {l} {r} d ok with run false pre s
    ... | nothing = refl
    ... | just t rewrite transfer {c} {l} {r} refl refl refl ok d false t = refl
