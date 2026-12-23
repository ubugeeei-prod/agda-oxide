{-# OPTIONS --safe --without-K #-}

module empty_implicits where

open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- A function from an empty type can be given any hidden argument that the
-- context has, since all of them are equal.
all-equal : (x y : ⊥) → x ≡ y
all-equal () y

module _ {B : ⊥ → Set} (proof : {x : ⊥} → B x) where
  -- The binder that the check introduces is such an argument,
  with-binder : {x : ⊥} → B x
  with-binder {x} = proof {x}

  -- and every other choice gives the same result.
  transport : {x y : ⊥} → x ≡ y → B x → B y
  transport refl b = b

  any-choice : (choice : ⊥ → ⊥) {x : ⊥} →
    transport (all-equal (choice x) x) (proof {choice x}) ≡ with-binder {x}
  any-choice choice {()}
