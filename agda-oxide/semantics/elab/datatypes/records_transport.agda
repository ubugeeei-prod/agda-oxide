{-# OPTIONS --safe --without-K #-}

module records_transport where

open import Agda.Builtin.Equality using (_≡_; refl)

transport : ∀ {ℓ ℓ′} {A : Set ℓ} (P : A → Set ℓ′) {x y : A} → x ≡ y → P x → P y
transport P refl p = p

record Fields (A : Set) (B : A → Set) (C : Set) : Set where
  constructor fields
  field
    carrier : A
    member : B carrier
    constant : C

-- [Type_parameter]: a field whose type is a parameter moves along the line
-- of that parameter. [Independent_field]: a field that mentions no earlier
-- field stays where its own type is constant.
type-parameter : ∀ {A A′ C : Set} (p : A ≡ A′) (a b : A) (c : C) →
  transport (λ X → Fields X (λ _ → X) C) p (fields a b c)
    ≡ fields (transport (λ X → X) p a) (transport (λ X → X) p b) c
type-parameter refl a b c = refl

-- [Family_parameter]: a field over the first one moves along the family,
-- taken at the first field.
family-parameter : ∀ {A C : Set} {B B′ : A → Set} (p : B ≡ B′)
  (a : A) (b : B a) (c : C) →
  transport (λ F → Fields A F C) p (fields a b c)
    ≡ fields a (transport (λ F → F a) p b) c
family-parameter refl a b c = refl

independent-field : ∀ {A C C′ : Set} {B : A → Set} (p : C ≡ C′)
  (a : A) (b : B a) (c : C) →
  transport (Fields A B) p (fields a b c)
    ≡ fields a b (transport (λ X → X) p c)
independent-field refl a b c = refl
