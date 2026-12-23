{-# OPTIONS --safe --without-K #-}

module macros where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Reflection
  using (Term; Name; TC; unify; con; def; arg; arg-info; visible; modality;
         relevant; quantity-ω)
open import Agda.Builtin.Unit using (⊤)

macro
  -- One written argument for the macro; the next one is for its result.
  apply-name : Name → Term → TC ⊤
  apply-name name hole = unify hole (def name [])

  next : Term → Term → TC ⊤
  next number hole = unify hole
    (con (quote suc)
      (arg (arg-info visible (modality relevant quantity-ω)) number ∷ []))

double : Nat → Nat
double n = n + n

-- The hole of the first macro is a function, whose result is the whole
-- application.
result : apply-name double 4 ≡ 8
result = refl

-- Without further arguments the hole is the goal itself.
goal : ∀ n → next n ≡ suc n
goal n = refl
