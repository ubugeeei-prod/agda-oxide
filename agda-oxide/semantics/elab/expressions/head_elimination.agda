{-# OPTIONS --safe --without-K #-}

module head_elimination where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Both forms of projection recover the hidden carrier from the record.
record Payload (A : Set) : Set where
  constructor wrap
  field value : A

open Payload using (value)

prefix : {A : Set} → Payload A → A
prefix x = value x

postfix : {A : Set} → Payload A → A
postfix x = x .value

same : ∀ {A} (x : Payload A) → prefix x ≡ postfix x
same x = refl

recover : (n : ℕ) → postfix (wrap n) ≡ n
recover n = refl

-- In a dependent partial type both the family and the inhabitant
-- ignore the choice of face proof.
module PartialFamily (P : Set) (A : .(_ : P) → Set) where
  Element : Set
  Element = .(p : P) → A p

  same-fiber : (p q : P) → A p ≡ A q
  same-fiber p q = refl

  same-value : (u : Element) (p q : P) → u p ≡ u q
  same-value u p q = refl
