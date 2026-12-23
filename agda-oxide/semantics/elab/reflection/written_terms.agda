{-# OPTIONS --safe --without-K #-}

module written_terms where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A term under some binders. [local] is bound inside the term, [free] is a
-- variable of its context.
data Term : Set where
  local free : ℕ → Term
  app : Term → Term → Term
  lam : Term → Term

-- [map_variables]: a free variable is replaced knowing how many binders are
-- above it.
map : (ℕ → ℕ → Term) → ℕ → Term → Term
map f bound (local i) = local i
map f bound (free i) = f bound i
map f bound (app t u) = app (map f bound t) (map f bound u)
map f bound (lam t) = lam (map f (suc bound) t)

cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} →
  a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

cong : {A B : Set} (f : A → B) {a a′ : A} → a ≡ a′ → f a ≡ f a′
cong f refl = refl

-- Keeping each variable keeps the written term.
map-free : ∀ bound t → map (λ _ i → free i) bound t ≡ t
map-free bound (local i) = refl
map-free bound (free i) = refl
map-free bound (app t u) = cong₂ app (map-free bound t) (map-free bound u)
map-free bound (lam t) = cong lam (map-free (suc bound) t)

-- Two visits are one, so moving the arguments of a substitution before or
-- after it gives the same term.
map-map : ∀ f g bound t →
  map g bound (map f bound t) ≡ map (λ b i → map g b (f b i)) bound t
map-map f g bound (local i) = refl
map-map f g bound (free i) = refl
map-map f g bound (app t u) = cong₂ app (map-map f g bound t) (map-map f g bound u)
map-map f g bound (lam t) = cong lam (map-map f g (suc bound) t)
