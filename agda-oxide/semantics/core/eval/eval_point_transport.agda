{-# OPTIONS --safe --without-K #-}

module eval_point_transport where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_clauses using (module FaceClauses)
open import eval_transport using (module TransportSelection)

-- A recursive constructor field repeats the datatype's parameters.
-- Read its application spine from the outside in, newest argument first.
module PointParameters (V : Set) where
  open import Agda.Builtin.Nat using (_==_)
  open FaceClauses using (==-sound)
  open TransportSelection V using (lookup)

  original : ℕ → ℕ → List ℕ → Bool
  original offset zero [] = true
  original offset (suc n) (i ∷ is) with i == offset
  ... | true = original (suc offset) n is
  ... | false = false
  original _ _ _ = false

  read : List V → List ℕ → List (Maybe V)
  read ρ [] = []
  read ρ (i ∷ is) = lookup ρ i ∷ read ρ is

  slots : List V → ℕ → ℕ → List (Maybe V)
  slots ρ offset zero = []
  slots ρ offset (suc n) = lookup ρ offset ∷ slots ρ (suc offset) n

  ordered : ∀ ρ offset n is → original offset n is ≡ true →
    read ρ is ≡ slots ρ offset n
  ordered ρ offset zero [] ok = refl
  ordered ρ offset zero (_ ∷ _) ()
  ordered ρ offset (suc n) [] ()
  ordered ρ offset (suc n) (i ∷ is) ok with i == offset in test
  ordered ρ offset (suc n) (i ∷ is) () | false
  ... | true with ==-sound i offset test
  ...   | refl rewrite ordered ρ (suc i) n is ok = refl

  skip : ∀ x ρ i n → slots (x ∷ ρ) (suc i) n ≡ slots ρ i n
  skip x ρ i zero = refl
  skip x ρ i (suc n) rewrite skip x ρ (suc i) n = refl

  -- The second domain skips one field. The result skips two.
  same : ∀ x y ρ n tail result →
    original 1 n tail ≡ true → original 2 n result ≡ true →
    read (x ∷ ρ) tail ≡ read (y ∷ x ∷ ρ) result
  same x y ρ n tail result t r
    rewrite ordered (x ∷ ρ) 1 n tail t
          | ordered (y ∷ x ∷ ρ) 2 n result r
          | skip y (x ∷ ρ) 1 n = refl

  swapped : original 1 2 (2 ∷ 1 ∷ []) ≡ false
  swapped = refl
