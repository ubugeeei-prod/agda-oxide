{-# OPTIONS --safe --without-K #-}

module abstraction_telescope where

open import Agda.Builtin.Equality using (_≡_; refl)

-- The clause binds [a] and [b], and matches on a value [w] that mentions only
-- [a]. The type of [b] may mention the value, as may the goal.
module Reorder {A : Set} {W : A → Set} {B : (a : A) → W a → Set}
    {G : (a : A) (w : W a) → B a w → Set} (value : (a : A) → W a) where

  -- The auxiliary function takes what the value depends on, then the value,
  -- then the arguments whose types mention it.
  Auxiliary : Set
  Auxiliary = (a : A) (w : W a) (b : B a w) → G a w b

  Clause : Set
  Clause = (a : A) (b : B a (value a)) → G a (value a) b

  -- Passing the value gives back the goal of the clause.
  call : Auxiliary → Clause
  call auxiliary a b = auxiliary a (value a) b

-- An argument whose type does not mention the value can stand on either side
-- of it.
module Swap {A : Set} {W : A → Set} {C : A → Set}
    {G : (a : A) → W a → C a → Set} where

  after : ((a : A) (c : C a) (w : W a) → G a w c) →
    (a : A) (w : W a) (c : C a) → G a w c
  after f a w c = f a c w

  before : ((a : A) (w : W a) (c : C a) → G a w c) →
    (a : A) (c : C a) (w : W a) → G a w c
  before f a c w = f a w c

  before-after : ∀ f → before (after f) ≡ f
  before-after f = refl

  after-before : ∀ f → after (before f) ≡ f
  after-before f = refl

-- With an equation, the call passes [refl]: the equation names the value.
module Equation {A : Set} {W : A → Set} {G : (a : A) → W a → Set}
    (value : (a : A) → W a) where

  call : ((a : A) (w : W a) → value a ≡ w → G a w) → (a : A) → G a (value a)
  call auxiliary a = auxiliary a (value a) refl
