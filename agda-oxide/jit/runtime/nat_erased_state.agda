{-# OPTIONS --safe --without-K #-}

module nat_erased_state where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)

------------------------------------------------------------------------
-- Constructor words and cells

-- A constructor without retained fields is the odd word 2·tag + 1. One
-- with fields is the byte offset of an arena cell, a multiple of 8. A
-- case reads the low bit first, so the two never meet.

odd : Nat → Bool
odd zero = false
odd (suc zero) = true
odd (suc (suc n)) = odd n

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero b = refl
+-suc (suc a) b rewrite +-suc a b = refl

double-even : (n : Nat) → odd (n + n) ≡ false
double-even zero = refl
double-even (suc n) rewrite +-suc n n = double-even n

tag-word : Nat → Nat
tag-word tag = suc (tag + tag)

flip : ∀ {n} → odd n ≡ false → odd (suc n) ≡ true
flip {zero} refl = refl
flip {suc zero} ()
flip {suc (suc n)} p = flip {n} p

tag-odd : (tag : Nat) → odd (tag-word tag) ≡ true
tag-odd tag = flip {tag + tag} (double-even tag)

double : Nat → Nat
double n = n + n

-- The offset of the k-th 8-byte word.
offset : Nat → Nat
offset k = double (double (double k))

cell-even : (k : Nat) → odd (offset k) ≡ false
cell-even k = double-even (double (double k))
