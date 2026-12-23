{-# OPTIONS --safe --without-K #-}

module unify_clause_inversion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A function by cases, given by the patterns of its clauses. A clause has
-- variables, an argument that its patterns stand for, and a result.
module Clause {Argument Result Head Variables : Set}
              (f : Argument → Result) (head : Result → Head)
              (shape : Variables → Argument) where
  -- The clause is the only one that can return the head [h] when every
  -- argument whose image has that head matches it.
  Only : Head → Set
  Only h = (x : Argument) → head (f x) ≡ h →
           Σ Variables λ v → x ≡ shape v

  cong : {A B : Set} (g : A → B) {x y : A} → x ≡ y → g x ≡ g y
  cong g refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  -- A solution of [f x = result] then assigns the pattern to [x], and its
  -- variables solve the unfolded equation that is compared next.
  invert : ∀ {h result} → Only h → head result ≡ h →
           (x : Argument) → f x ≡ result →
           Σ Variables λ v → Σ (x ≡ shape v) λ _ → f (shape v) ≡ result
  invert only same x equation with only x (trans (cong head equation) same)
  ... | v , matched =
    v , matched , trans (cong f (sym matched)) equation

-- [raised ?x = suc (suc n)] assigns [suc n] by its second clause.
raised : Nat → Nat
raised zero = zero
raised (suc n) = suc (suc n)

example : ∀ x n → raised x ≡ suc (suc n) → x ≡ suc n
example (suc x) .x refl = refl
