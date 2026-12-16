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

-- For a single face variable, compare the systems at every point
-- of the line with that variable set to its upper endpoint.
module Wall (I A : Set) where
  restrict : (I → System A) → I → A
  restrict sides j = select true (sides j)

  replace-outside : (low low′ high : I → A) (j : I) →
    restrict (λ k → system (low k) (high k)) j ≡
    restrict (λ k → system (low′ k) (high k)) j
  replace-outside low low′ high j =
    higher-independent (low j) (low′ j) (high j)

  recover-inside : (low low′ high high′ : I → A) →
    ((j : I) → restrict (λ k → system (low k) (high k)) j ≡
               restrict (λ k → system (low′ k) (high′ k)) j) →
    (j : I) → high j ≡ high′ j
  recover-inside low low′ high high′ agree j = agree j

  -- Enumerating [i ∨ ~ i] visits the same two faces as [~ i ∨ i].
  -- A point of this boundary is an endpoint assignment, not an
  -- arbitrary element of the ambient interval I.
  flip : Bool → Bool
  flip false = true
  flip true = false

  Agreement : (I → System A) → (I → System A) → Set
  Agreement direct reversed =
    (j : I) (b : Bool) → select b (direct j) ≡ select (flip b) (reversed j)

  both-faces : (a b c d : I → A) →
    ((j : I) → a j ≡ d j) → ((j : I) → b j ≡ c j) →
    Agreement (λ j → system (a j) (b j)) (λ j → system (c j) (d j))
  both-faces a b c d low high j false = low j
  both-faces a b c d low high j true = high j

  recover-low : (a b c d : I → A) →
    Agreement (λ j → system (a j) (b j)) (λ j → system (c j) (d j)) →
    (j : I) → a j ≡ d j
  recover-low a b c d agree j = agree j false

  recover-high : (a b c d : I → A) →
    Agreement (λ j → system (a j) (b j)) (λ j → system (c j) (d j)) →
    (j : I) → b j ≡ c j
  recover-high a b c d agree j = agree j true
