{-# OPTIONS --safe --without-K #-}

module selected_projections where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; reduce; withReduceDefs; unify; typeError; def; con;
         arg; arg-info; visible; modality; relevant; quantity-ω; lit; nat)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

record Pair : Set where
  constructor pair
  field left right : Nat

two : Nat
two = 2

three : Nat
three = 3

macro
  -- Unfolds only the field. The definition that it selects stays as written.
  select : Term → TC ⊤
  select hole =
    bindTC (withReduceDefs (true , quote Pair.left ∷ []) (reduce application))
      λ where
        (def (quote two) []) → unify hole (lit (nat 1))
        _ → typeError []
    where
    explicit = arg-info visible (modality relevant quantity-ω)
    receiver = con (quote pair)
      (arg explicit (def (quote two) []) ∷ arg explicit (def (quote three) []) ∷ [])
    application = def (quote Pair.left) (arg explicit receiver ∷ [])

selected : select ≡ 1
selected = refl
