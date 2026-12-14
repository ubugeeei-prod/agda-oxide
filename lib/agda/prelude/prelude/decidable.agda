{-# OPTIONS --safe --without-K #-}

-- Decisions: a Boolean answer together with its evidence.
module prelude.decidable where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.logic using (¬_; ⊥-elim)

data Dec {a} (A : Set a) : Set a where
  yes : A → Dec A
  no : ¬ A → Dec A

-- The Boolean answer of a decision.
does : ∀ {a} {A : Set a} → Dec A → Bool
does (yes _) = true
does (no _) = false

-- A decision procedure for equality.
DecEq : ∀ {a} → Set a → Set a
DecEq A = (x y : A) → Dec (x ≡ y)

map′ : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → (B → A) → Dec A → Dec B
map′ f g (yes x) = yes (f x)
map′ f g (no ¬x) = no (λ y → ¬x (g y))

¬? : ∀ {a} {A : Set a} → Dec A → Dec (¬ A)
¬? (yes x) = no (λ ¬x → ¬x x)
¬? (no ¬x) = yes ¬x

-- A decision that answers yes holds.
from-yes : ∀ {a} {A : Set a} (d : Dec A) → does d ≡ true → A
from-yes (yes x) _ = x
from-yes (no _) ()

-- A proposition that holds is decided yes.
does-yes : ∀ {a} {A : Set a} (d : Dec A) → A → does d ≡ true
does-yes (yes _) _ = refl
does-yes (no ¬x) x = ⊥-elim (¬x x)
