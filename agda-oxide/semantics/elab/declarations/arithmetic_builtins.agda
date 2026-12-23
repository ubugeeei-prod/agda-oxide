{-# OPTIONS --safe --without-K #-}

module arithmetic_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)

-- NATMINUS permits the right-zero check to split on the first argument
-- when reduction of an open subtraction is blocked on that argument.
module Subtraction (f : Nat → Nat → Nat)
                   (base : f zero zero ≡ zero)
                   (positive : ∀ n → f (suc n) zero ≡ suc n)
                   (saturated : ∀ m → f zero (suc m) ≡ zero)
                   (cancel : ∀ n m → f (suc n) (suc m) ≡ f n m) where

  right-zero : ∀ n → f n zero ≡ n
  right-zero zero = base
  right-zero (suc n) = positive n

  agrees : ∀ n m → f n m ≡ n - m
  agrees n zero = right-zero n
  agrees zero (suc m) = saturated m
  agrees (suc n) (suc m) rewrite cancel n m = agrees n m
