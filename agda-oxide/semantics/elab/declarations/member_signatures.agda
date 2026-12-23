{-# OPTIONS --safe --without-K #-}

module member_signatures where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Value : Set} where

  -- A signature over its parameters, as the type it gives to their values.
  data Signature (Type : Set₁) : ℕ → Set₁ where
    body : Type → Signature Type zero
    pi : ∀ {count} → (Value → Signature Type count) → Signature Type (suc count)

  data Values : ℕ → Set where
    [] : Values zero
    _∷_ : ∀ {count} → Value → Values count → Values (suc count)

  specialize : ∀ {Type count} → Signature Type count → Values count → Type
  specialize (body type) [] = type
  specialize (pi rest) (value ∷ values) = specialize (rest value) values

  -- The members of a module take its parameters first.
  Member : ∀ {count} → Signature Set count → Set
  Member (body type) = type
  Member (pi rest) = ∀ value → Member (rest value)

  -- So a copy at the arguments has the specialized signature.
  copy : ∀ {count} (signature : Signature Set count) → Member signature →
    (values : Values count) → specialize signature values
  copy (body _) member [] = member
  copy (pi rest) member (value ∷ values) = copy (rest value) (member value) values

data Visibility : Set where
  explicit implicit : Visibility

-- The visibility of the binders that a projection shares with its parent.
inherit : List Visibility → List Visibility → List Visibility
inherit (parent ∷ parents) (_ ∷ member) = parent ∷ inherit parents member
inherit _ member = member

length : List Visibility → ℕ
length [] = zero
length (_ ∷ rest) = suc (length rest)

-- No binder is added or lost.
same-length : ∀ parent member → length (inherit parent member) ≡ length member
same-length [] member = refl
same-length (_ ∷ _) [] = refl
same-length (_ ∷ parent) (_ ∷ member) rewrite same-length parent member = refl
