{-# OPTIONS --safe --without-K #-}

-- Booleans, their connectives, and the facts that case analysis needs.
module prelude.bool where

open import Agda.Builtin.Bool public using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import prelude.logic using (⊥)

infixr 6 _∧_
infixr 5 _∨_
infix 0 if_then_else_

not : Bool → Bool
not true = false
not false = true

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

if_then_else_ : ∀ {a} {A : Set a} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- The proposition that a Boolean is true.
T : Bool → Set
T true = ⊤
T false = ⊥

true≢false : true ≡ false → ⊥
true≢false ()

∨-false-left : ∀ a {b} → (a ∨ b) ≡ false → a ≡ false
∨-false-left true ()
∨-false-left false p = refl

∨-false-right : ∀ a {b} → (a ∨ b) ≡ false → b ≡ false
∨-false-right true ()
∨-false-right false p = p

∧-true-left : ∀ a {b} → (a ∧ b) ≡ true → a ≡ true
∧-true-left true p = refl
∧-true-left false ()

∧-true-right : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
∧-true-right true p = p
∧-true-right false ()

not-false : ∀ {b} → not b ≡ true → b ≡ false
not-false {true} ()
not-false {false} p = refl

-- Case analysis on a test whose outcome a proof needs.
inspect : ∀ {a} {A : Set a} (b : Bool) →
  (b ≡ true → A) → (b ≡ false → A) → A
inspect true t f = t refl
inspect false t f = f refl
