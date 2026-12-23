{-# OPTIONS --safe --without-K #-}

module sizes_subtyping where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Subtyping of function types: the domain is contravariant and the
-- codomain covariant. A coercion is a function, so both follow.
data Type : Set₁ where
  base : Set → Type
  _⇒_ : Type → Type → Type

⟦_⟧ : Type → Set
⟦ base A ⟧ = A
⟦ A ⇒ B ⟧ = ⟦ A ⟧ → ⟦ B ⟧

data _⊑_ : Type → Type → Set₁ where
  ground : ∀ {A B} → (A → B) → base A ⊑ base B
  arrow : ∀ {A A′ B B′} → A′ ⊑ A → B ⊑ B′ → (A ⇒ B) ⊑ (A′ ⇒ B′)

coerce : ∀ {A B} → A ⊑ B → ⟦ A ⟧ → ⟦ B ⟧
coerce (ground f) = f
coerce (arrow domain codomain) f x = coerce codomain (f (coerce domain x))

reflexive : ∀ A → A ⊑ A
reflexive (base A) = ground (λ x → x)
reflexive (A ⇒ B) = arrow (reflexive A) (reflexive B)

-- Coercing the argument and the result separately composes with
-- application, which is why the domain is compared in reverse.
applies : ∀ {A A′ B B′} (domain : A′ ⊑ A) (codomain : B ⊑ B′)
          (f : ⟦ A ⇒ B ⟧) (x : ⟦ A′ ⟧) →
          coerce (arrow domain codomain) f x ≡ coerce codomain (f (coerce domain x))
applies domain codomain f x = refl

transitive : ∀ {A B C} → A ⊑ B → B ⊑ C → A ⊑ C
transitive (ground f) (ground g) = ground (λ x → g (f x))
transitive (arrow a b) (arrow a′ b′) = arrow (transitive a′ a) (transitive b b′)
