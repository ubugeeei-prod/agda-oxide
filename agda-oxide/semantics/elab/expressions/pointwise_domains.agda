{-# OPTIONS --safe --without-K #-}

module pointwise_domains where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- In [λ x → f x], the declared type of f fixes the type of x. The binder
-- can then be checked at once, whatever the result family is.
module Supplied {A : Set} {B : A → Set} {C : (x : A) → B x → Set}
                (f : (x : A) → Σ (B x) (C x)) where
  pointwise : (x : A) → Σ (B x) (C x)
  pointwise = λ x → f x

  unchanged : pointwise ≡ f
  unchanged = refl

-- Evidence in the body can instead depend on the domain itself. The type
-- of x must be known before the evidence is looked up.
module Waiting where
  record Point (A : Set) : Set where
    field
      base : A

  open Point using (base)

  constant : {A : Set} → Point A → A → Σ A (λ _ → A)
  constant p x = base p , x

  at-domain : {A : Set} (p : Point A) → A → Σ A (λ _ → A)
  at-domain p = λ x → constant p x
