{-# OPTIONS --safe --without-K #-}

-- Empty, unit, product, dependent pair, and sum types, with negation.
module prelude.logic where

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Primitive using (_⊔_)
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit public using (⊤; tt)

data ⊥ : Set where

⊥-elim : ∀ {a} {A : Set a} → ⊥ → A
⊥-elim ()

infix 3 ¬_

¬_ : ∀ {a} → Set a → Set a
¬ A = A → ⊥

infix 4 _≢_

_≢_ : ∀ {a} {A : Set a} → A → A → Set a
x ≢ y = ¬ (x ≡ y)

contradiction : ∀ {a b} {A : Set a} {B : Set b} → A → ¬ A → B
contradiction a ¬a = ⊥-elim (¬a a)

infixr 2 _×_

_×_ : ∀ {a b} → Set a → Set b → Set _
A × B = Σ A (λ _ → B)

∃ : ∀ {a b} {A : Set a} → (A → Set b) → Set _
∃ = Σ _

infixr 1 _⊎_

data _⊎_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

[_,_] : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →
  (A → C) → (B → C) → A ⊎ B → C
[ f , g ] (inj₁ x) = f x
[ f , g ] (inj₂ y) = g y
