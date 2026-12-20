{-# OPTIONS --safe --without-K #-}
module metas_function_clause where

open import Agda.Builtin.Equality using (_≡_; refl)

data Index : Set where
  base : Index
  step : Index → Index

Family : Set → Index → Set
Family A base = Index
Family A (step n) = A → Family A n

record Operations : Set₁ where
  field
    Carrier : Set → Index → Set
    apply : {A : Set} {n : Index} → Family (Carrier A n) n

module _ (ops : Operations) where
  open Operations ops using (Carrier; apply)

  -- An explicit argument selects the only function clause.
  -- Its type determines the predecessor left open by that selection.
  inferred : {A : Set} (n : Index) → Carrier A (step n) → Family (Carrier A (step n)) n
  inferred n x = apply x

  agrees : {A : Set} (n : Index) (x : Carrier A (step n)) →
           inferred n x ≡ apply {A} {step n} x
  agrees n x = refl
