-- feature: universe_levels/polymorphism
-- expect: accept
-- A constructor argument of type `Set ℓ` fits in `Set₁` only when
-- `lsuc ℓ ≤ 1`, so the universe check solves the level of `K` to zero.
-- The same holds for a record field in `Set₁`.
module ch28_universe_levels.ex24_argument_level_from_sort where

open import Agda.Primitive using (Level)

P : ∀ {a} → Set a → Set a
P A = A → A

data List (A : Set) : Set where
  [] : List A

data T : Set₁ where
  t : ∀ {A K} → P K → (A → K) → List A → T

record R : Set₁ where
  field
    r : ∀ {K} → P K → Set
