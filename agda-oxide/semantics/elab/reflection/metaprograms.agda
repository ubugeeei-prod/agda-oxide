{-# OPTIONS --safe --without-K #-}

module metaprograms where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Keep the interpreter model and all proof modules available here.
open import tc_interpreter public using
  ( TC; return; bind; failure; catch; solve
  ; Outcome; done; failed; exhausted; run
  ; catch-undoes; catch-exhausted; left-unit; example
  ; module Commit
  )
open import reflected_terms public using (_×_; _,,_; module Tactics)
open import reflection_values public using (module ReflectedPairs)
open import reflected_clauses public using
  (module CopatternSpine; module RecordEquivSpine)
open import reflection_declarations public using (module MacroGeneration)
open import reflection_queries public using
  (module DefaultReduction; module ProjectionReduction; module RemainingDomain)

-- The instance selects the operation after getContext for any local input.
module InstanceAction where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  record Choice : Set where
    constructor choice
    field flag : Bool

  choose : Bool → R.Term → R.TC ⊤
  choose true h = R.unify h (R.lit (R.nat 7))
  choose false h = R.unify h (R.lit (R.nat 3))

  module _ ⦃ c : Choice ⦄ where
    macro
      pick : R.Term → R.TC ⊤
      pick h = R.bindTC R.getContext λ _ → choose (Choice.flag c) h

  instance
    selected : Choice
    selected = choice true

  value : ℕ → ℕ
  value x = pick

  selected-branch : ∀ x → value x ≡ 7
  selected-branch x = refl

-- The same reflected argument reaches the macro in prefix and infix form.
module MixfixQuotation where
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  macro
    _≈:_ : R.Term → ℕ → R.Term → R.TC ⊤
    t ≈: k = R.unify t

  inferred = suc zero ≈: 2

  checked : ℕ
  checked = _≈:_ (suc zero) 2

  same : inferred ≡ checked
  same = refl

  value : inferred ≡ 1
  value = refl

module Callback where
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  record Monad (M : Set → Set) : Set₁ where
    field pure : ∀ {A} → A → M A
  open Monad ⦃ ... ⦄ using (pure)

  instance
    tc : Monad R.TC
    Monad.pure tc = R.returnTC

  macro
    go : (ℕ → R.TC R.Term) → R.Term → R.TC ⊤
    go f h = R.bindTC (f 0) (R.unify h)

  result : ℕ
  result = go λ _ → pure (R.lit (R.nat 1))

  law : result ≡ 1
  law = refl
