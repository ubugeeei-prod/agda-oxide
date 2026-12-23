{-# OPTIONS --safe --without-K #-}

module extended_lambdas where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Reflection
  using (Term; Clause; Arg; arg; arg-info; visible; modality; relevant;
         quantity-ω; clause; con; def; pat-lam)

-- Gives a lambda the type at which it is quoted.
at-bool : (Bool → Bool) → Bool
at-bool f = f true

explicit : {A : Set} → A → Arg A
explicit = arg (arg-info visible (modality relevant quantity-ω))

quoted : List Clause → Term
quoted clauses = def (quote at-bool) (explicit (pat-lam clauses []) ∷ [])

at-true at-false : Clause
at-true = clause [] (explicit (con (quote true) []) ∷ []) (con (quote false) [])
at-false = clause [] (explicit (con (quote false) []) ∷ []) (con (quote true) [])

-- The clauses keep the order in which they are written.
_ : quoteTerm (at-bool λ { true → false ; false → true }) ≡
    quoted (at-true ∷ at-false ∷ [])
_ = refl

_ : quoteTerm (at-bool λ { false → true ; true → false }) ≡
    quoted (at-false ∷ at-true ∷ [])
_ = refl
