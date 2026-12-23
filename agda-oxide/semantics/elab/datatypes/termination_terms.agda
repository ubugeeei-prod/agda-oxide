{-# OPTIONS --safe --without-K #-}

module termination_terms where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data Term : Set where
  other member meta : Term
  app : Term → Term → Term

infixr 5 _or_

_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

-- Scan an application from its argument to its head, so that a long chain
-- of applications ends in a tail call.
may-call : Term → Bool
may-call other = false
may-call member = true
may-call meta = true
may-call (app fn argument) = may-call argument or may-call fn

-- What can become a call: a member, or a metavariable solved by one.
data Exposes : Term → Set where
  member : Exposes member
  meta : Exposes meta
  fn : ∀ {f x} → Exposes f → Exposes (app f x)
  argument : ∀ {f x} → Exposes x → Exposes (app f x)

or-right : ∀ a {b} → b ≡ true → (a or b) ≡ true
or-right true _ = refl
or-right false holds = holds

or-left : ∀ {a} b → a ≡ true → (a or b) ≡ true
or-left _ refl = refl

-- The scan misses none of them.
complete : ∀ {term} → Exposes term → may-call term ≡ true
complete member = refl
complete meta = refl
complete (fn {x = x} exposed) = or-right (may-call x) (complete exposed)
complete (argument {f = f} exposed) = or-left (may-call f) (complete exposed)
