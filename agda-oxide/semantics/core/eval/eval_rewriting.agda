{-# OPTIONS --safe --without-K #-}

module eval_rewriting where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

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
