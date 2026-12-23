{-# OPTIONS --safe --without-K #-}

module unify_flexible where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Solutions of [?P Γ x = ?B Γ y] agree at every pair of private
-- arguments. Each side therefore ignores its own private argument, and
-- both factor through the shared context.
module Shared {Context Left Right Value : Set}
              (left : Context → Left → Value)
              (right : Context → Right → Value)
              (agree : ∀ γ x y → left γ x ≡ right γ y) where

  sym : ∀ {a b : Value} → a ≡ b → b ≡ a
  sym refl = refl

  trans : ∀ {a b c : Value} → a ≡ b → b ≡ c → a ≡ c
  trans refl same = same

  left-ignores : Right → ∀ γ x x' → left γ x ≡ left γ x'
  left-ignores y γ x x' = trans (agree γ x y) (sym (agree γ x' y))

  right-ignores : Left → ∀ γ y y' → right γ y ≡ right γ y'
  right-ignores x γ y y' = trans (sym (agree γ x y)) (agree γ x y')

  narrowed : Left → Right →
             Σ (Context → Value) λ shared →
             Σ (∀ γ x → left γ x ≡ shared γ) λ _ →
             ∀ γ y → right γ y ≡ shared γ
  narrowed x₀ y₀ =
    (λ γ → left γ x₀) ,
    left-ignores' ,
    λ γ y → sym (agree γ x₀ y)
    where
    left-ignores' : ∀ γ x → left γ x ≡ left γ x₀
    left-ignores' γ x = left-ignores y₀ γ x x₀
