{-# OPTIONS --safe --without-K #-}

module definition_body where

open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The implicit level in List Item is fixed by the later definition.
module MutualAlias where
  mutual
    Items = List Item
    Item = ℕ

  first : Items
  first = zero ∷ []

  first-β : first ≡ (zero ∷ [])
  first-β = refl
