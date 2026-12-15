{-# OPTIONS --safe --without-K #-}

module builtin_types where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _*_; _==_)
  renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The kernel evaluates these builtins directly on literals. The clauses in
-- the embedded modules remain the definition; these laws are consequences the
-- literal fast paths must agree with.
+-∸-cancel : ∀ n m → (n + m) - n ≡ m
+-∸-cancel zero m = refl
+-∸-cancel (suc n) m = +-∸-cancel n m

∸-self : ∀ n → n - n ≡ 0
∸-self zero = refl
∸-self (suc n) = ∸-self n

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

*-zeroˡ : ∀ n → 0 * n ≡ 0
*-zeroˡ n = refl

literal-arithmetic : (2 + 3) * 4 - 5 ≡ 15
literal-arithmetic = refl
