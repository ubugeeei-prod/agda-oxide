{-# OPTIONS --safe --without-K #-}

module eval_reduction_rules where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- A waiting rule records the first unresolved metavariable. A later
-- match may still reduce. An undecidable non-linear comparison cuts
-- off the search before any later rule can change its outcome.
data Result : Set where
  matched unmatched undecided : Result
  waiting : ℕ → Result

data Choice : Set where
  reduce : Choice
  stuck : Maybe ℕ → Choice

choose : Maybe ℕ → List Result → Choice
choose b [] = stuck b
choose b (matched ∷ rs) = reduce
choose b (unmatched ∷ rs) = choose b rs
choose b (undecided ∷ rs) = stuck b
choose nothing (waiting m ∷ rs) = choose (just m) rs
choose (just b) (waiting m ∷ rs) = choose (just b) rs

first-blocker : ∀ b m rs →
  choose nothing (waiting b ∷ waiting m ∷ rs) ≡ choose (just b) rs
first-blocker b m rs = refl

stop : ∀ b rs → choose b (undecided ∷ matched ∷ rs) ≡ stuck b
stop b rs = refl

skip : List ℕ → List Result → List Result
skip [] rs = rs
skip (m ∷ ms) rs = waiting m ∷ skip ms rs

still-reduces : ∀ b ms rs → choose b (skip ms (matched ∷ rs)) ≡ reduce
still-reduces b [] rs = refl
still-reduces nothing (m ∷ ms) rs = still-reduces (just m) ms rs
still-reduces (just b) (m ∷ ms) rs = still-reduces (just b) ms rs
