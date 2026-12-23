{-# OPTIONS --safe --without-K #-}

module metas_function_sorts where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_; lsuc)

-- The codomain's level joins rigid summands with an open one. Equating the
-- whole join with an outer level leaves room to show the rigid part again.
absorb : ∀ (rigid open-level : Level) {outer : Level} →
         (rigid ⊔ open-level) ≡ outer → (rigid ⊔ outer) ≡ outer
absorb rigid open-level refl = refl

-- A codomain whose level cannot mention the bound variable has a sort.
Function : ∀ {a b} (A : Set a) (B : A → Set b) → Set (a ⊔ b)
Function A B = (x : A) → B x

successor : ∀ {a b} (A : Set a) → Set (lsuc b ⊔ a)
successor {b = b} A = Function A (λ _ → Set b)
