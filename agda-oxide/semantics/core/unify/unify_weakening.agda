{-# OPTIONS --safe --without-K #-}

module unify_weakening where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Symbolic captures name variables below the fresh point. A lambda
-- carries an inert binder tag. A Pi's two levels and domain live in
-- the surrounding context, its codomain under one more variable.
data Body : Set where
  var : ℕ → Body
  head : ℕ → Body
  app : Body → Body → Body
  lam : ℕ → Body → Body
  pi : Body → Body → Body → Body → Body

Ren : Set
Ren = ℕ → ℕ

under : Ren → Ren
under ρ zero = zero
under ρ (suc i) = suc (ρ i)

rename : Ren → Body → Body
rename ρ (var i) = var (ρ i)
rename ρ (head h) = head h
rename ρ (app f x) = app (rename ρ f) (rename ρ x)
rename ρ (lam tag t) = lam tag (rename (under ρ) t)
rename ρ (pi u v a b) =
  pi (rename ρ u) (rename ρ v) (rename ρ a) (rename (under ρ) b)

Agrees : Ren → Ren → Ren → Set
Agrees σ ρ τ = ∀ i → σ (ρ i) ≡ τ i

lift : ∀ {σ ρ τ} → Agrees σ ρ τ → Agrees (under σ) (under ρ) (under τ)
lift eq zero = refl
lift eq (suc i) rewrite eq i = refl

compose : ∀ σ ρ τ → Agrees σ ρ τ → ∀ t →
          rename σ (rename ρ t) ≡ rename τ t
compose σ ρ τ eq (var i) rewrite eq i = refl
compose σ ρ τ eq (head h) = refl
compose σ ρ τ eq (app f x)
  rewrite compose σ ρ τ eq f | compose σ ρ τ eq x = refl
compose σ ρ τ eq (lam tag t)
  rewrite compose (under σ) (under ρ) (under τ) (lift {σ} {ρ} {τ} eq) t = refl
compose σ ρ τ eq (pi u v a b)
  rewrite compose σ ρ τ eq u | compose σ ρ τ eq v | compose σ ρ τ eq a
        | compose (under σ) (under ρ) (under τ) (lift {σ} {ρ} {τ} eq) b = refl

extend : ℕ → Ren → Ren
extend x σ zero = x
extend x σ (suc i) = σ i

-- A successful syntax probe establishes the first equality. The
-- lambda's own binder remains at zero on both sides of the comparison.
opening : ∀ x σ wide short → wide ≡ rename (under suc) short →
          rename (under (extend x σ)) wide ≡ rename (under σ) short
opening x σ .(rename (under suc) short) short refl =
  compose (under (extend x σ)) (under suc) (under σ)
          (lift {extend x σ} {suc} {σ} (λ i → refl)) short

-- Fix the partner, orientation and state in the predicate. This lemma
-- assumes a completed inspection independent of the unused point.
reuse : ∀ (accepted : Body → Set) x σ wide short →
        wide ≡ rename (under suc) short →
        accepted (rename (under (extend x σ)) wide) →
        accepted (rename (under σ) short)
reuse accepted x σ wide short eq proof
  rewrite opening x σ wide short eq = proof
