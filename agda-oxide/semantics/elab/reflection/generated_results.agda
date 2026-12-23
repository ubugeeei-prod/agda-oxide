{-# OPTIONS --safe --without-K #-}

module generated_results where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Atom : Set} where

  data Type : Set where
    atom : Atom → Type
    pi : Type → Type → Type

  codomain : ℕ → Type → Maybe Type
  codomain zero type = just type
  codomain (suc count) (pi _ body) = codomain count body
  codomain (suc count) (atom _) = nothing

  generated : List Type → Type → Type
  generated [] result = result
  generated (domain ∷ telescope) result = pi domain (generated telescope result)

  length : List Type → ℕ
  length [] = zero
  length (_ ∷ telescope) = suc (length telescope)

  -- Below its whole telescope a generated signature is the written result.
  written-result : ∀ telescope result →
    codomain (length telescope) (generated telescope result) ≡ just result
  written-result [] result = refl
  written-result (_ ∷ telescope) result = written-result telescope result
