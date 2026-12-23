{-# OPTIONS --safe --without-K #-}

module eval_tags where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

----------------------------------------------------------------------
-- Reading the constructor of a clause without running its body.
--
-- A clause may bind surplus arguments before a constructor applied to its
-- fields. `select` counts binders and applications but never looks at an
-- argument. Proves that a selected tag is the head of the value that the
-- clause evaluates to, whatever the arguments are.

module Selection (Tag Value : Set) where

  data Body : Set where
    con : Tag → Body
    apply : Body → (List Value → Value) → Body
    other : (List Value → Maybe Tag) → Body

  data Clause : Set where
    bind : Clause → Clause
    body : Body → Clause

  head : ℕ → Body → Maybe Tag
  head fuel (con c) = just c
  head zero (apply f x) = nothing
  head (suc fuel) (apply f x) = head fuel f
  head fuel (other read) = nothing

  select : ℕ → Clause → Maybe Tag
  select zero (body b) = head 64 b
  select (suc extra) (bind t) = select extra t
  select _ _ = nothing

  evaluate : Body → List Value → Maybe Tag
  evaluate (con c) env = just c
  evaluate (apply f x) env = evaluate f env
  evaluate (other read) env = read env

  run : Clause → List Value → List Value → Maybe Tag
  run (body b) env [] = evaluate b env
  run (body b) env (_ ∷ _) = nothing
  run (bind t) env [] = nothing
  run (bind t) env (x ∷ xs) = run t (x ∷ env) xs

  length : List Value → ℕ
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  head-sound : ∀ fuel b env {c} → head fuel b ≡ just c →
    evaluate b env ≡ just c
  head-sound fuel (con c) env found = found
  head-sound zero (apply f x) env ()
  head-sound (suc fuel) (apply f x) env found = head-sound fuel f env found
  head-sound fuel (other read) env ()

  sound : ∀ t env arguments {c} → select (length arguments) t ≡ just c →
    run t env arguments ≡ just c
  sound (body b) env [] found = head-sound 64 b env found
  sound (body b) env (_ ∷ _) ()
  sound (bind t) env [] ()
  sound (bind t) env (x ∷ xs) found = sound t (x ∷ env) xs found
