{-# OPTIONS --safe --without-K #-}

module inferred_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; unify; typeError; strErr; pi; arg; abs; def; lit; nat)
open import Agda.Builtin.Unit using (⊤)

Size : Set
Size = Nat

-- The last argument determines the hidden type, which the tactic then sees
-- with the names that the binder of the variable has.
macro
  type-of : {A : Set} → A → Term → TC ⊤
  type-of {A} _ hole = unify hole (lit (nat 0))

constant : (f : Size → Size) → Nat
constant f = type-of f

_ : constant (λ n → n) ≡ 0
_ = refl
