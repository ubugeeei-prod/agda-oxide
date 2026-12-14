module Example where

open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

-- A group: a monoid in which every element has a two-sided inverse.
record Group (G : Set) : Set where
  infixl 7 _∙_
  field
    _∙_       : G → G → G
    e         : G
    _⁻¹       : G → G
    assoc     : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    identityˡ : ∀ x → e ∙ x ≡ x
    identityʳ : ∀ x → x ∙ e ≡ x
    inverseˡ  : ∀ x → x ⁻¹ ∙ x ≡ e
    inverseʳ  : ∀ x → x ∙ x ⁻¹ ≡ e

-- Theorems that hold in every group.
module Theorems {G : Set} (𝔾 : Group G) where
  open Group 𝔾 using (_∙_; e; _⁻¹; assoc; identityˡ; identityʳ; inverseˡ; inverseʳ)

  -- Left cancellation: multiply both sides by a⁻¹.
  cancelˡ : ∀ a x y → a ∙ x ≡ a ∙ y → x ≡ y
  cancelˡ a x y p =
    x               ≡⟨ sym (identityˡ x) ⟩
    e ∙ x           ≡⟨ cong (_∙ x) (sym (inverseˡ a)) ⟩
    a ⁻¹ ∙ a ∙ x    ≡⟨ assoc (a ⁻¹) a x ⟩
    a ⁻¹ ∙ (a ∙ x)  ≡⟨ cong (a ⁻¹ ∙_) p ⟩
    a ⁻¹ ∙ (a ∙ y)  ≡⟨ sym (assoc (a ⁻¹) a y) ⟩
    a ⁻¹ ∙ a ∙ y    ≡⟨ cong (_∙ y) (inverseˡ a) ⟩
    e ∙ y           ≡⟨ identityˡ y ⟩
    y               ∎

  -- The identity is unique: any left identity is e.
  identity-unique : ∀ u → (∀ x → u ∙ x ≡ x) → u ≡ e
  identity-unique u left = trans (sym (identityʳ u)) (left e)

  -- Inverses are unique: anything that cancels a on the right is a⁻¹.
  inverse-unique : ∀ a b → a ∙ b ≡ e → b ≡ a ⁻¹
  inverse-unique a b p = cancelˡ a b (a ⁻¹) (trans p (sym (inverseʳ a)))

  -- Inversion is an involution.
  inverse-involutive : ∀ a → (a ⁻¹) ⁻¹ ≡ a
  inverse-involutive a = sym (inverse-unique (a ⁻¹) a (inverseˡ a))

  -- The inverse of a product reverses the order.
  inverse-product : ∀ a b → (a ∙ b) ⁻¹ ≡ b ⁻¹ ∙ a ⁻¹
  inverse-product a b = sym (inverse-unique (a ∙ b) (b ⁻¹ ∙ a ⁻¹) (
    a ∙ b ∙ (b ⁻¹ ∙ a ⁻¹)    ≡⟨ assoc a b (b ⁻¹ ∙ a ⁻¹) ⟩
    a ∙ (b ∙ (b ⁻¹ ∙ a ⁻¹))  ≡⟨ cong (a ∙_) (sym (assoc b (b ⁻¹) (a ⁻¹))) ⟩
    a ∙ (b ∙ b ⁻¹ ∙ a ⁻¹)    ≡⟨ cong (λ t → a ∙ (t ∙ a ⁻¹)) (inverseʳ b) ⟩
    a ∙ (e ∙ a ⁻¹)           ≡⟨ cong (a ∙_) (identityˡ (a ⁻¹)) ⟩
    a ∙ a ⁻¹                 ≡⟨ inverseʳ a ⟩
    e                        ∎))

-- The cyclic group ℤ/3ℤ: rotation by one step generates addition.
data ℤ₃ : Set where
  0₃ 1₃ 2₃ : ℤ₃

rot : ℤ₃ → ℤ₃
rot 0₃ = 1₃
rot 1₃ = 2₃
rot 2₃ = 0₃

infixl 6 _+₃_
_+₃_ : ℤ₃ → ℤ₃ → ℤ₃
0₃ +₃ b = b
1₃ +₃ b = rot b
2₃ +₃ b = rot (rot b)

-₃_ : ℤ₃ → ℤ₃
-₃ 0₃ = 0₃
-₃ 1₃ = 2₃
-₃ 2₃ = 1₃

rot³ : ∀ c → rot (rot (rot c)) ≡ c
rot³ 0₃ = refl
rot³ 1₃ = refl
rot³ 2₃ = refl

-- Rotating the left summand rotates the sum.
rot-+ : ∀ b c → rot b +₃ c ≡ rot (b +₃ c)
rot-+ 0₃ c = refl
rot-+ 1₃ c = refl
rot-+ 2₃ c = sym (rot³ c)

+₃-assoc : ∀ a b c → (a +₃ b) +₃ c ≡ a +₃ (b +₃ c)
+₃-assoc 0₃ b c = refl
+₃-assoc 1₃ b c = rot-+ b c
+₃-assoc 2₃ b c =
  rot (rot b) +₃ c    ≡⟨ rot-+ (rot b) c ⟩
  rot (rot b +₃ c)    ≡⟨ cong rot (rot-+ b c) ⟩
  rot (rot (b +₃ c))  ∎

+₃-identityʳ : ∀ a → a +₃ 0₃ ≡ a
+₃-identityʳ 0₃ = refl
+₃-identityʳ 1₃ = refl
+₃-identityʳ 2₃ = refl

ℤ₃-group : Group ℤ₃
ℤ₃-group = record
  { _∙_ = _+₃_ ; e = 0₃ ; _⁻¹ = -₃_
  ; assoc = +₃-assoc ; identityˡ = λ _ → refl ; identityʳ = +₃-identityʳ
  ; inverseˡ = λ { 0₃ → refl ; 1₃ → refl ; 2₃ → refl }
  ; inverseʳ = λ { 0₃ → refl ; 1₃ → refl ; 2₃ → refl } }

-- The general theorems now apply to ℤ/3ℤ.
open Theorems ℤ₃-group using (inverse-product; inverse-involutive)

example : -₃ (1₃ +₃ 1₃) ≡ (-₃ 1₃) +₃ (-₃ 1₃)
example = inverse-product 1₃ 1₃

generator : 1₃ +₃ 1₃ +₃ 1₃ ≡ 0₃
generator = refl
