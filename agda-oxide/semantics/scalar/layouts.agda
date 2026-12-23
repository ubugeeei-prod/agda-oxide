{-# OPTIONS --safe --without-K #-}

module layouts where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A signature is an operation when it takes exactly the given number of
-- arguments and every argument and the result are the one datatype. The
-- check stops at the first argument too many or too few.
data Type (Name : Set) : Set where
  datatype : Name → Type Name
  function : Name → Type Name → Type Name

operation : {Name : Set} → Name → Nat → Type Name
operation name zero = datatype name
operation name (suc arity) = function name (operation name arity)

module Check {Name : Set} (same : Name → Name → Bool)
             (reflexive : ∀ name → same name name ≡ true)
             (sound : ∀ m n → same m n ≡ true → m ≡ n) where

  is-operation : Name → Nat → Type Name → Bool
  is-operation name zero (datatype result) = same result name
  is-operation name (suc arity) (function domain codomain) with same domain name
  ... | true = is-operation name arity codomain
  ... | false = false
  is-operation name zero (function _ _) = false
  is-operation name (suc _) (datatype _) = false

  accepts : ∀ name arity → is-operation name arity (operation name arity) ≡ true
  accepts name zero = reflexive name
  accepts name (suc arity) rewrite reflexive name = accepts name arity

  only : ∀ name arity type → is-operation name arity type ≡ true →
         type ≡ operation name arity
  only name zero (datatype result) ok rewrite sound result name ok = refl
  only name (suc arity) (function domain codomain) ok
    with same domain name in domain-ok
  ... | true
    rewrite sound domain name domain-ok | only name arity codomain ok = refl
  only name (suc arity) (function domain codomain) () | false
  only name zero (function _ _) ()
  only name (suc _) (datatype _) ()
