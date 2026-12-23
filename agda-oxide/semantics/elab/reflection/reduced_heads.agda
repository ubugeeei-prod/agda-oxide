{-# OPTIONS --safe --without-K #-}

module reduced_heads where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; reduce; unify; typeError; strErr; def; lit; nat; arg)
open import Agda.Builtin.Unit using (⊤)

record Cell : Set where
  field value : Nat

cell : Cell
cell = record { value = 3 }

-- Weak head reduction of a projection leaves the literal it selects.
macro
  selected : Term → TC ⊤
  selected hole = bindTC (reduce (def (quote Cell.value) (visible-cell ∷ []))) λ where
      (lit (nat 3)) → unify hole (lit (nat 1))
      _ → typeError (strErr "not reduced" ∷ [])
    where
    open import Agda.Builtin.Reflection
      using (Arg; arg-info; visible; modality; relevant; quantity-ω)
    visible-cell : Arg Term
    visible-cell =
      arg (arg-info visible (modality relevant quantity-ω)) (def (quote cell) [])

result : Nat
result = selected

_ : result ≡ 1
_ = refl
