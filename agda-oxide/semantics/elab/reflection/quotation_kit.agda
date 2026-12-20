{-# OPTIONS --safe --without-K #-}

module quotation_kit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The reflected argument builder uses a left-associated application.
-- Recovering the spine from the outside must restore the original order.
module Constructor (Field : Set) where
  data Term : Set where
    head : Term
    apply : Term → Field → Term

  build : Term → List Field → Term
  build t [] = t
  build t (x ∷ xs) = build (apply t x) xs

  fields : Term → List Field → List Field
  fields head xs = xs
  fields (apply t x) xs = fields t (x ∷ xs)

  recover : ∀ t xs → fields (build t xs) [] ≡ fields t xs
  recover t [] = refl
  recover t (x ∷ xs) = recover (apply t x) xs

  in-order : ∀ xs → fields (build head xs) [] ≡ xs
  in-order xs = recover head xs

-- A fresh hint can contain dots without introducing another module.
module Generated where
  open import Agda.Builtin.Reflection
    using (Arg; arg; arg-info; visible; modality; relevant; quantity-ω;
           bindTC; freshName; declareDef; getType; defineFun; clause; def; var)
  open import Agda.Builtin.Nat using (Nat)
  vis : ∀ {A : Set} → A → Arg A
  vis = arg (arg-info visible (modality relevant quantity-ω))
  module Outer (n : Nat) where
    unquoteDecl out =
      bindTC (freshName "Outer.aux") λ helper →
      bindTC (declareDef (vis helper) (quoteTerm Nat)) λ _ →
      bindTC (getType helper) λ ty →
      bindTC (declareDef (vis out) ty) λ _ →
      bindTC (defineFun out (clause [] [] (def helper []) ∷ [])) λ _ →
      defineFun helper (clause [] [] (var 0 []) ∷ [])
  law : Outer.out 2 ≡ 2
  law = refl
