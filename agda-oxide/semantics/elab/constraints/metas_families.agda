{-# OPTIONS --safe --without-K #-}

module metas_families where

open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A family applied to a fresh argument has the sort of its codomain. The
-- argument is not in that sort, so it is the level of the whole family.
Family : ∀ {a} → Set a → (b : Level) → Set _
Family A b = A → Set b

fibre : ∀ {a b} {A : Set a} → Family A b → A → Set b
fibre B x = B x

-- An eta expansion of a family is the family.
expanded : ∀ {a b} {A : Set a} (B : Family A b) → (λ x → fibre B x) ≡ B
expanded B = refl

-- A function into the family joins the domain's level with the codomain's.
Section : ∀ {a b} {A : Set a} → Family A b → Set (a ⊔ b)
Section {A = A} B = (x : A) → fibre B x

same-section : ∀ {a b} {A : Set a} (B : Family A b) →
               Section B ≡ ((x : A) → B x)
same-section B = refl
