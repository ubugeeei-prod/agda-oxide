{-# OPTIONS --safe --without-K #-}

module declared_types where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {Value Type : Set} where

  -- The type of a definition: a result over the values of its arguments.
  data Signature : Set where
    result : Type → Signature
    pi : (Value → Signature) → Signature

  data Applies : Signature → List Value → Type → Set where
    done : ∀ {type} → Applies (result type) [] type
    argument : ∀ {body value rest type} →
      Applies (body value) rest type → Applies (pi body) (value ∷ rest) type

  data Outcome (signature : Signature) (values : List Value) : Set where
    typed : ∀ type → Applies signature values type → Outcome signature values
    unknown : Outcome signature values

  -- Reading the type off the signature gives the type of the application.
  receiver : ∀ signature values → Outcome signature values
  receiver (result type) [] = typed type done
  receiver (result _) (_ ∷ _) = unknown
  receiver (pi _) [] = unknown
  receiver (pi body) (value ∷ rest) with receiver (body value) rest
  ... | typed type applies = typed type (argument applies)
  ... | unknown = unknown

  -- An application has one type, so the reading cannot disagree with it.
  unique : ∀ {signature values left right} →
    Applies signature values left → Applies signature values right →
    left ≡ right
  unique done done = refl
  unique (argument left) (argument right) = unique left right

-- An eta expansion by a hidden argument keeps the definition's type.
module _ {A : Set} {B : A → Set} (f : ∀ {x} → B x) where

  expanded : ∀ {x} → B x
  expanded {x} = f {x}

  same : ∀ {x} → expanded {x} ≡ f {x}
  same = refl
