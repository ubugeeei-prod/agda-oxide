{-# OPTIONS --safe --without-K #-}

module awaited_goals where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; withNormalisation; blockTC; blockerMeta;
         unify; typeError; meta; def; lit; nat)
open import Agda.Builtin.Unit using (⊤)

macro
  -- Waits until its goal is known, and only solves a number.
  seven : Term → TC ⊤
  seven hole = withNormalisation true
    (bindTC (inferType hole) λ where
      (meta goal _) → blockTC (blockerMeta goal)
      (def (quote Nat) []) → unify hole (lit (nat 7))
      _ → typeError [])

first : {A : Set} → A → A → A
first x _ = x

three : Nat
three = 3

-- The goal of the macro is known from the argument after it.
waited : first seven three ≡ 7
waited = refl
