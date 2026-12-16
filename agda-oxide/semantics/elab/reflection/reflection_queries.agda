{-# OPTIONS --safe --without-K #-}

module reflection_queries where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The default reduction setting can be read and reapplied by a macro.
module DefaultReduction where
  open import Agda.Builtin.Bool using (Bool; false)
  open import Agda.Builtin.List using (List; [])
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  seven : ℕ
  seven = 7

  inspect : Σ Bool (λ _ → List R.Name) → R.Term → R.TC ⊤
  inspect (false , []) h = R.bindTC (R.normalise (R.def (quote seven) [])) (R.unify h)
  inspect _ h = R.typeError []

  macro
    supply : R.Term → R.TC ⊤
    supply h = R.bindTC R.askReduceDefs λ options →
      R.withReduceDefs options (R.bindTC R.askReduceDefs λ current → inspect current h)

  value : ℕ
  value = supply

  result : value ≡ 7
  result = refl

-- Excluding a proper projection leaves record beta available. The
-- observer checks that the queried exclusion names that exact field.
module ProjectionReduction where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  record Box : Set where
    constructor box
    field value : ℕ

  get : ℕ
  get = Box.value (box 7)

  observe : R.Term → R.Term → R.TC ⊤
  observe (R.lit (R.nat n)) h = R.noConstraints (R.unify h (R.lit (R.nat n)))
  observe _ _ = R.typeError []

  inspect : Σ Bool (λ _ → List R.Name) → R.Term → R.TC ⊤
  inspect (false , n ∷ []) h with R.primQNameEquality n (quote Box.value)
  ... | true = R.bindTC (R.normalise (R.def (quote get) [])) λ t → observe t h
  ... | false = R.typeError []
  inspect _ h = R.typeError []

  macro
    supply : R.Term → R.TC ⊤
    supply h = R.withReduceDefs (false , quote Box.value ∷ [])
      (R.bindTC R.askReduceDefs λ opts → inspect opts h)

  result : supply ≡ 7
  result = refl

-- Applied parameters leave the next hidden binder and its alias visible.
module RemainingDomain where
  open import Agda.Builtin.List using ([])
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  Index : Set
  Index = ℕ

  family : {A : Set} → A → {n : Index} → Set
  family _ {n} = ℕ

  inspect : R.Term → R.Term → R.TC ⊤
  inspect (R.pi (R.arg (R.arg-info R.hidden _) (R.def (quote Index) [])) _) h =
    R.unify h (quoteTerm zero)
  inspect _ h = R.typeError []

  macro
    domain : R.Term → R.Term → R.TC ⊤
    domain t h = R.bindTC (R.inferType t) λ ty → inspect ty h

  result : domain (family zero) ≡ zero
  result = refl
