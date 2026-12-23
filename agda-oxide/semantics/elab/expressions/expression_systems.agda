{-# OPTIONS --safe --without-K #-}

module expression_systems where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A point in the union may carry either face witness. The branches
-- cannot inspect their proof arguments. The intersection condition is
-- necessary and sufficient for the result to ignore this choice.
module Union (P Q A : Set) (u : .(_ : P) → A) (v : .(_ : Q) → A) where
  data Covered : Set where
    left : P → Covered
    right : Q → Covered

  select : Covered → A
  select (left p) = u p
  select (right q) = v q

  Agrees : Set
  Agrees = (p : P) (q : Q) → u p ≡ v q

  Independent : Set
  Independent = (x y : Covered) → select x ≡ select y

  reverse : ∀ {a b : A} → a ≡ b → b ≡ a
  reverse refl = refl

  sufficient : Agrees → Independent
  sufficient sides (left p) (left r) = refl
  sufficient sides (right q) (right s) = refl
  sufficient sides (left p) (right q) = sides p q
  sufficient sides (right q) (left p) = reverse (sides p q)

  necessary : Independent → Agrees
  necessary same p q = same (left p) (right q)
