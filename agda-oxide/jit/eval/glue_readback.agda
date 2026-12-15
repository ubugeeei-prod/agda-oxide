{-# OPTIONS --safe --without-K #-}

module glue_readback where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import glue using (Outcome; spend)

-- Both operands run in the current state, even when projecting the
-- first field. Either operation may exhaust its budget or block.
module Image (State : Set)
             (first second : State → (Nat → State → Outcome) → Outcome)
             (consume : Nat → State → Outcome) where
  data Pair : Set where
    pair : Nat → Nat → Pair

  get : Bool → Pair → Nat
  get false (pair x y) = x
  get true (pair x y) = y

  ordinary : Bool → State → Outcome
  ordinary choice s =
    second s λ y t → first t λ x u → consume (get choice (pair x y)) u

  direct : Bool → State → Outcome
  direct false s = second s λ _ t → first t λ x u → consume x u
  direct true s = second s λ y t → first t λ _ u → consume y u

  preserves-image : ∀ choice s → ordinary choice s ≡ direct choice s
  preserves-image false s = refl
  preserves-image true s = refl

-- A clean readback depends only on the guarded inputs. Its key includes
-- the branch, endpoint, projection, level and captured operands. An
-- invocation with insufficient fuel or depth takes the ordinary path.
-- The current environment and comparison are deliberately outside the key.
record Read : Set where
  constructor read
  field
    work : Nat
    body : Nat

module Projection (Key Environment : Set)
                  (quoteBody : Key → Read)
                  (apply : Nat → Environment → Nat → Outcome) where
  run : Read → Environment → Nat → Outcome
  run (read ticks code) env fuel = spend ticks fuel (apply code env)

  -- Depth and cleanliness are premises of the model, as is validity of
  -- the observed body. No comparison result is part of the observation.
  preserves-read : ∀ old current → old ≡ current →
    ∀ compiled → quoteBody old ≡ compiled →
    ∀ env fuel → run (quoteBody current) env fuel ≡ run compiled env fuel
  preserves-read _ _ refl _ refl env fuel = refl
