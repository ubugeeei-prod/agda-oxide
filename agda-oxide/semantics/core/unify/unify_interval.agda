{-# OPTIONS --safe --without-K #-}

module unify_interval where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import unify_arguments using (trans; cong)

infixr 6 _&&_
infixr 5 _||_

_&&_ : Bool → Bool → Bool
true && b = b
false && _ = false

_||_ : Bool → Bool → Bool
true || _ = true
false || b = b

not : Bool → Bool
not true = false
not false = true

-- The four-element De Morgan algebra.
data M : Set where
  o a b l : M

infixr 6 _⊓ᵐ_
infixr 5 _⊔ᵐ_

_⊓ᵐ_ : M → M → M
o ⊓ᵐ _ = o
l ⊓ᵐ y = y
a ⊓ᵐ o = o
a ⊓ᵐ a = a
a ⊓ᵐ b = o
a ⊓ᵐ l = a
b ⊓ᵐ o = o
b ⊓ᵐ a = o
b ⊓ᵐ b = b
b ⊓ᵐ l = b

_⊔ᵐ_ : M → M → M
o ⊔ᵐ y = y
l ⊔ᵐ _ = l
a ⊔ᵐ o = a
a ⊔ᵐ a = a
a ⊔ᵐ b = l
a ⊔ᵐ l = l
b ⊔ᵐ o = b
b ⊔ᵐ a = l
b ⊔ᵐ b = b
b ⊔ᵐ l = l

¬ᵐ : M → M
¬ᵐ o = l
¬ᵐ a = a
¬ᵐ b = b
¬ᵐ l = o

eqM : M → M → Bool
eqM o o = true
eqM a a = true
eqM b b = true
eqM l l = true
eqM _ _ = false

eqM-sound : ∀ x y → eqM x y ≡ true → x ≡ y
eqM-sound o o _ = refl
eqM-sound a a _ = refl
eqM-sound b b _ = refl
eqM-sound l l _ = refl
eqM-sound o a ()
eqM-sound o b ()
eqM-sound o l ()
eqM-sound a o ()
eqM-sound a b ()
eqM-sound a l ()
eqM-sound b o ()
eqM-sound b a ()
eqM-sound b l ()
eqM-sound l o ()
eqM-sound l a ()
eqM-sound l b ()

-- Laws of M, checked over all of its elements.
every : (M → Bool) → Bool
every p = p o && p a && p b && p l

&&-left : ∀ {x y} → (x && y) ≡ true → x ≡ true
&&-left {true} _ = refl
&&-left {false} ()

&&-right : ∀ {x y} → (x && y) ≡ true → y ≡ true
&&-right {true} p = p
&&-right {false} ()

every-sound : ∀ p → every p ≡ true → ∀ x → p x ≡ true
every-sound p e o = &&-left e
every-sound p e a = &&-left (&&-right {p o} e)
every-sound p e b = &&-left (&&-right {p a} (&&-right {p o} e))
every-sound p e l = &&-right {p b} (&&-right {p a} (&&-right {p o} e))

law1 : ∀ (f g : M → M) → every (λ x → eqM (f x) (g x)) ≡ true → ∀ x → f x ≡ g x
law1 f g e x = eqM-sound (f x) (g x) (every-sound (λ x → eqM (f x) (g x)) e x)

law2 : ∀ (f g : M → M → M) → every (λ x → every (λ y → eqM (f x y) (g x y))) ≡ true →
  ∀ x y → f x y ≡ g x y
law2 f g e x y =
  eqM-sound (f x y) (g x y)
    (every-sound (λ y → eqM (f x y) (g x y))
      (every-sound (λ x → every (λ y → eqM (f x y) (g x y))) e x) y)

law3 : ∀ (f g : M → M → M → M) →
  every (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) ≡ true →
  ∀ x y z → f x y z ≡ g x y z
law3 f g e x y z =
  eqM-sound (f x y z) (g x y z)
    (every-sound (λ z → eqM (f x y z) (g x y z))
      (every-sound (λ y → every (λ z → eqM (f x y z) (g x y z)))
        (every-sound (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) e x)
        y)
      z)

⊓ᵐ-assoc : ∀ x y z → (x ⊓ᵐ y) ⊓ᵐ z ≡ x ⊓ᵐ (y ⊓ᵐ z)
⊓ᵐ-assoc = law3 (λ x y z → (x ⊓ᵐ y) ⊓ᵐ z) (λ x y z → x ⊓ᵐ (y ⊓ᵐ z)) refl

⊔ᵐ-assoc : ∀ x y z → (x ⊔ᵐ y) ⊔ᵐ z ≡ x ⊔ᵐ (y ⊔ᵐ z)
⊔ᵐ-assoc = law3 (λ x y z → (x ⊔ᵐ y) ⊔ᵐ z) (λ x y z → x ⊔ᵐ (y ⊔ᵐ z)) refl

⊓ᵐ-distrib-left : ∀ x y z → x ⊓ᵐ (y ⊔ᵐ z) ≡ (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)
⊓ᵐ-distrib-left = law3 (λ x y z → x ⊓ᵐ (y ⊔ᵐ z)) (λ x y z → (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)) refl

⊓ᵐ-distrib-right : ∀ x y z → (y ⊔ᵐ z) ⊓ᵐ x ≡ (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)
⊓ᵐ-distrib-right = law3 (λ x y z → (y ⊔ᵐ z) ⊓ᵐ x) (λ x y z → (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)) refl

⊓ᵐ-unit : ∀ x → x ⊓ᵐ l ≡ x
⊓ᵐ-unit = law1 (λ x → x ⊓ᵐ l) (λ x → x) refl

⊔ᵐ-unit : ∀ x → x ⊔ᵐ o ≡ x
⊔ᵐ-unit = law1 (λ x → x ⊔ᵐ o) (λ x → x) refl

⊓ᵐ-zero : ∀ x → x ⊓ᵐ o ≡ o
⊓ᵐ-zero = law1 (λ x → x ⊓ᵐ o) (λ _ → o) refl

¬-⊓ᵐ : ∀ x y → ¬ᵐ (x ⊓ᵐ y) ≡ ¬ᵐ x ⊔ᵐ ¬ᵐ y
¬-⊓ᵐ = law2 (λ x y → ¬ᵐ (x ⊓ᵐ y)) (λ x y → ¬ᵐ x ⊔ᵐ ¬ᵐ y) refl

¬-⊔ᵐ : ∀ x y → ¬ᵐ (x ⊔ᵐ y) ≡ ¬ᵐ x ⊓ᵐ ¬ᵐ y
¬-⊔ᵐ = law2 (λ x y → ¬ᵐ (x ⊔ᵐ y)) (λ x y → ¬ᵐ x ⊓ᵐ ¬ᵐ y) refl

¬-¬ : ∀ x → ¬ᵐ (¬ᵐ x) ≡ x
¬-¬ = law1 (λ x → ¬ᵐ (¬ᵐ x)) (λ x → x) refl

⊔ᵐ-comm : ∀ x y → x ⊔ᵐ y ≡ y ⊔ᵐ x
⊔ᵐ-comm = law2 (λ x y → x ⊔ᵐ y) (λ x y → y ⊔ᵐ x) refl

⊔ᵐ-distrib : ∀ x y z → x ⊔ᵐ (y ⊓ᵐ z) ≡ (x ⊔ᵐ y) ⊓ᵐ (x ⊔ᵐ z)
⊔ᵐ-distrib = law3 (λ x y z → x ⊔ᵐ (y ⊓ᵐ z)) (λ x y z → (x ⊔ᵐ y) ⊓ᵐ (x ⊔ᵐ z)) refl

-- The order of M.
infix 4 _≤_
_≤_ : M → M → Set
x ≤ y = x ⊔ᵐ y ≡ y

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
≤-trans {x} {y} {z} p q =
  trans (cong (x ⊔ᵐ_) (sym q)) (trans (sym (⊔ᵐ-assoc x y z)) (trans (cong (_⊔ᵐ z) p) q))

≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
≤-antisym {x} {y} p q = trans (sym q) (trans (⊔ᵐ-comm y x) p)

≤-lub : ∀ {x y z} → x ≤ z → y ≤ z → x ⊔ᵐ y ≤ z
≤-lub {x} {y} {z} p q = trans (⊔ᵐ-assoc x y z) (trans (cong (x ⊔ᵐ_) q) p)

≤-glb : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ x ⊓ᵐ y
≤-glb {x} {y} {z} p q = trans (⊔ᵐ-distrib z x y) (cong₂ _⊓ᵐ_ p q)

≤-left : ∀ x y → x ≤ x ⊔ᵐ y
≤-left = law2 (λ x y → x ⊔ᵐ (x ⊔ᵐ y)) (λ x y → x ⊔ᵐ y) refl

≤-right : ∀ x y → y ≤ x ⊔ᵐ y
≤-right = law2 (λ x y → y ⊔ᵐ (x ⊔ᵐ y)) (λ x y → x ⊔ᵐ y) refl

⊓ᵐ-left : ∀ x y → x ⊓ᵐ y ≤ x
⊓ᵐ-left = law2 (λ x y → (x ⊓ᵐ y) ⊔ᵐ x) (λ x y → x) refl

⊓ᵐ-right : ∀ x y → x ⊓ᵐ y ≤ y
⊓ᵐ-right = law2 (λ x y → (x ⊓ᵐ y) ⊔ᵐ y) (λ x y → y) refl

≤-top : ∀ x → x ≤ l
≤-top = law1 (λ x → x ⊔ᵐ l) (λ _ → l) refl
