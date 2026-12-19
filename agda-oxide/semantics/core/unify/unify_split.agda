{-# OPTIONS --safe --without-K #-}

module unify_split where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A finite model of the observations after transport. The result type
-- and extent are fixed by the surrounding comparison. Both walls and
-- the base must agree, even for maps with different argument lists.
data Box (A : Set) : Set where
  box : A → A → A → Box A

image : ∀ {A B : Set} → (A → B) → Box A → Box B
image f (box base low high) = box (f base) (f low) (f high)

apply : ∀ {A B : Set} → Box (A → B) → A → Box B
apply (box base low high) x = box (base x) (low x) (high x)

agree : ∀ {A : Set} {b l h b′ l′ h′ : A} →
  b ≡ b′ → l ≡ l′ → h ≡ h′ → box b l h ≡ box b′ l′ h′
agree refl refl refl = refl

compare-applied : ∀ {A B X : Set} (f : A → X → B) (g : A → B)
  (x : X) (base low high : A) →
  f base x ≡ g base → f low x ≡ g low → f high x ≡ g high →
  apply (image f (box base low high)) x ≡ image g (box base low high)
compare-applied f g x base low high b l h = agree b l h

recover-base : ∀ {A : Set} {b l h b′ l′ h′ : A} →
  box b l h ≡ box b′ l′ h′ → b ≡ b′
recover-base refl = refl
