{-# OPTIONS --safe --without-K #-}

module eval_rewriting where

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

-- Model the known Pi prefix independently of the instantiated remainder.
-- A point argument is relevant only at a path coordinate.
module Endpoints where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Agda.Builtin.Nat using (zero; suc)

  data Binder : Set where
    ordinary coordinate : Binder

  selects : List Binder → List Bool → Bool
  selects [] xs = false
  selects (_ ∷ bs) [] = false
  selects (ordinary ∷ bs) (x ∷ xs) = selects bs xs
  selects (coordinate ∷ bs) (false ∷ xs) = selects bs xs
  selects (coordinate ∷ bs) (true ∷ xs) = true

  prefix : ℕ → List Binder → List Binder
  prefix zero bs = bs
  prefix (suc n) bs = ordinary ∷ prefix n bs

  candidate : ℕ → List Bool → Bool
  candidate n [] = false
  candidate (suc n) (_ ∷ xs) = candidate n xs
  candidate zero (true ∷ xs) = true
  candidate zero (false ∷ xs) = candidate zero xs

  skip-sound : ∀ n bs xs → candidate n xs ≡ false →
    selects (prefix n bs) xs ≡ false
  skip-sound zero [] xs _ = refl
  skip-sound zero (_ ∷ bs) [] _ = refl
  skip-sound zero (b ∷ bs) (true ∷ xs) ()
  skip-sound zero (ordinary ∷ bs) (false ∷ xs) no = skip-sound zero bs xs no
  skip-sound zero (coordinate ∷ bs) (false ∷ xs) no = skip-sound zero bs xs no
  skip-sound (suc n) bs [] _ = refl
  skip-sound (suc n) bs (_ ∷ xs) no = skip-sound n bs xs no
