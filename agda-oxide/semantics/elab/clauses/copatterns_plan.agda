{-# OPTIONS --safe --without-K #-}

module copatterns_plan where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The functions of the two fields of a dependent pair. The type of the second
-- mentions the first field through the definition itself.
module Fields {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
    (first : (a : A) → B a) (second : (a : A) → C a (first a)) where

  definition : (a : A) → Σ (B a) (C a)
  definition a = first a , second a

  -- Reading the first field off the definition gives back its function, so
  -- the second has the type at which it was declared.
  first-field : ∀ a → fst (definition a) ≡ first a
  first-field a = refl

  second-field : ∀ a → snd (definition a) ≡ second a
  second-field a = refl

-- An omitted field at an impossible argument needs no clause.
data Empty : Set where

omitted : {A : Set} {B : A → Set} → (A → Empty) → (a : A) → B a
omitted none a with none a
... | ()
