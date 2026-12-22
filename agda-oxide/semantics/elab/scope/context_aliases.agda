{-# OPTIONS --safe --without-K #-}

module context_aliases where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- A retained call may observe every argument, including arguments
-- absent from its reduct. Compare environments on the entire spine.
module Call {Value Result : Set} (before after : Nat → Value) where

  arguments : (Nat → Value) → List Nat → List Value
  arguments env [] = []
  arguments env (i ∷ rest) = env i ∷ arguments env rest

  data Unchanged : List Nat → Set where
    empty : Unchanged []
    keep : ∀ {i rest} → before i ≡ after i → Unchanged rest →
           Unchanged (i ∷ rest)

  same-arguments : ∀ {xs} → Unchanged xs →
                   arguments before xs ≡ arguments after xs
  same-arguments empty = refl
  same-arguments (keep eq rest) rewrite eq | same-arguments rest = refl

  retain : (apply : List Value → Result) → ∀ {xs} → Unchanged xs →
           apply (arguments before xs) ≡ apply (arguments after xs)
  retain apply ok rewrite same-arguments ok = refl
