{-# OPTIONS --safe --without-K #-}

module metas_nested_sections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)

-- The equation [m x ⊔ i ⊔ j = n] of a nested section, and one use of each
-- level at a point.
record Section {X : Set} (i j : Level) (point : X) : Set where
  field
    inner : X → Level
    outer : Level
    join : ∀ x → (inner x ⊔ i ⊔ j) ≡ outer
    exact : inner point ≡ i

open Section using (inner; outer; join; exact)

-- Both assignments satisfy the equation and its witness.
candidate : ∀ {X : Set} (i j : Level) (point : X) → Section i j point
candidate i j point =
  record { inner = λ _ → i ; outer = i ⊔ j ; join = λ _ → refl ; exact = refl }

-- The witness for the inner level already fixes the outer one.
outer-level : ∀ {X : Set} {i j : Level} {point : X} (s : Section i j point) →
              outer s ≡ (i ⊔ j)
outer-level {i = i} {j = j} {point = point} s =
  finish (exact s) (join s point)
  where
  finish : ∀ {k l : Level} → k ≡ i → (k ⊔ i ⊔ j) ≡ l → l ≡ (i ⊔ j)
  finish refl refl = refl
