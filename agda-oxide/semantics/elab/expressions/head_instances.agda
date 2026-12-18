{-# OPTIONS --safe --without-K #-}

module head_instances where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A nondependent application can take its result type from the target.
-- Both the selected instance and the projected function remain observable.
module PatternLaw where
  record Choice : Set where
    constructor choose
    field point : Bool

  record Law (A : Set) : Set where
    constructor law
    field run : A → Bool

  build : {A : Set} → ⦃ Choice ⦄ → (Bool → A → Bool) → Law A
  build ⦃ c ⦄ f = law (f (Choice.point c))

  apply : {A B : Set} → ⦃ Choice ⦄ → (A → B) → A → B
  apply f x = f x

  keep : {A : Set} → Law A → Law A
  keep r = r

  Pair : Set
  Pair = Σ Bool (λ _ → Bool → Bool)

  select : ⦃ Choice ⦄ → Law Pair
  select = apply keep (build (λ i (x , q) → q i))

  computes : (i x : Bool) (q : Bool → Bool) →
             Law.run (select ⦃ choose i ⦄) (x , q) ≡ q i
  computes i x q = refl
