-- Vectors and finite indices.
--
-- `Vec A n` is a list of exactly `n` elements, and `Fin n` a number below
-- `n`. Because the lengths are in the types, a case split leaves out the
-- impossible cases: `head` of a vector of length `suc n` has no `[]`
-- case, and a `Fin n` always points inside a `Vec A n`.

module vectors_and_fin where

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

module _ {A B C : Set} where

  -- 1. Split on `xs`: only the `_∷_` case remains.
  head : {n : Nat} → Vec A (suc n) → A
  head xs = {! xs !}

  -- 2. The tail is one shorter.
  tail : {n : Nat} → Vec A (suc n) → Vec A n
  tail xs = {! xs !}

  -- 3. Split on the length to make `n` copies.
  replicate : (n : Nat) → A → Vec A n
  replicate n x = {! n !}

  -- 4. Split on both vectors: lengths agree, so only matching cases remain.
  zipWith : {n : Nat} → (A → B → C) → Vec A n → Vec B n → Vec C n
  zipWith f xs ys = {! xs ys !}

  -- 5. Look up the element at a position; split on the index, then on the
  --    vector.
  lookup : {n : Nat} → Vec A n → Fin n → A
  lookup xs i = {! i !}
