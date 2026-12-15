{-# OPTIONS --safe --without-K #-}

module unify_projected_systems where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A two-branch partial system after assignment to its deciding variable.
-- Model the selected branch separately from the receiver's other fields.
record System (A : Set) : Set where
  constructor system
  field
    low high : A

select : ∀ {A : Set} → Bool → System A → A
select false (system low _) = low
select true (system _ high) = high

project : ∀ {A B : Set} → (A → B) → System A → System B
project projection (system low high) = system (projection low) (projection high)

project-selected : ∀ {A B : Set} (projection : A → B) (values : System A)
                   (point : Bool) →
                   select point (project projection values) ≡
                   projection (select point values)
project-selected _ (system _ _) false = refl
project-selected _ (system _ _) true = refl

-- The other branch can vary without changing the value on the face.
lower-independent : ∀ {A : Set} (low high high′ : A) →
                    select false (system low high) ≡
                    select false (system low high′)
lower-independent _ _ _ = refl

higher-independent : ∀ {A : Set} (low low′ high : A) →
                     select true (system low high) ≡
                     select true (system low′ high)
higher-independent _ _ _ = refl
