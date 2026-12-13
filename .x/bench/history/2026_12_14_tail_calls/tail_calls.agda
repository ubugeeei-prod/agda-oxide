{-# OPTIONS --safe --without-K #-}

module tail_calls where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

sum : Nat → Nat → Nat
sum a zero = a
sum a (suc n) = sum (a + suc n) n

triangle : Nat → Nat
triangle zero = zero
triangle (suc n) = suc n + triangle n

zero-right : (a : Nat) → a + zero ≡ a
zero-right zero = refl
zero-right (suc a) rewrite zero-right a = refl

associate : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
associate zero b c = refl
associate (suc a) b c rewrite associate a b c = refl

accumulator : (a n : Nat) → sum a n ≡ a + triangle n
accumulator a zero rewrite zero-right a = refl
accumulator a (suc n)
  rewrite accumulator (a + suc n) n | associate a (suc n) (triangle n) = refl

workload : (n : Nat) → sum 0 n ≡ triangle n
workload = accumulator 0
