{-# OPTIONS --safe --without-K #-}

module equality_motives where

open import Agda.Builtin.Equality using (_≡_; refl)

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- The proof is checked before the motive, since it fixes both endpoints.
-- The order in which the two operands arrive does not change the result.
proof-first : {A : Set} {x y : A} → x ≡ y → (P : A → Set) → P x → P y
proof-first q P = subst P q

same-transport : {A : Set} {x y : A} (q : x ≡ y) (P : A → Set) (p : P x) →
  proof-first q P p ≡ subst P q p
same-transport q P p = refl

-- A motive over the values of a map is the motive of the mapped equation.
through-map : {A B : Set} (f : A → B) (P : B → Set) {x y : A} (q : x ≡ y)
  (p : P (f x)) → subst (λ a → P (f a)) q p ≡ subst P (cong f q) p
through-map f P refl p = refl
