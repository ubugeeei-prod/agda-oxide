{-# OPTIONS --safe --without-K #-}

module natural where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The tail and direct Fibonacci programs share one reference.
fib : Nat → Nat
fib zero = zero
fib (suc zero) = suc zero
fib (suc (suc n)) = fib (suc n) + fib n

go : Nat → Nat → Nat → Nat
go a b zero = a
go a b (suc n) = go b (a + b) n

zero-right : (a : Nat) → a + zero ≡ a
zero-right zero = refl
zero-right (suc a) rewrite zero-right a = refl

shift : (a b : Nat) → a + suc b ≡ suc (a + b)
shift zero b = refl
shift (suc a) b rewrite shift a b = refl

commute : (a b : Nat) → a + b ≡ b + a
commute a zero = zero-right a
commute a (suc b) rewrite shift a b | commute a b = refl

-- Starting at two adjacent terms, n steps reach the term n further on.
ahead : (k n : Nat) → go (fib k) (fib (suc k)) n ≡ fib (n + k)
ahead k zero = refl
ahead k (suc n)
  rewrite commute (fib k) (fib (suc k)) | ahead (suc k) n | shift n k = refl

tail-direct : (n : Nat) → go 0 1 n ≡ fib n
tail-direct n rewrite ahead 0 n | zero-right n = refl

-- The sum program adds suc k to the sum of the first k naturals.
triangle : Nat → Nat
triangle zero = zero
triangle (suc k) = suc k + triangle k

sum : Nat → Nat
sum zero = zero
sum (suc k) = suc k + sum k

same-sum : (n : Nat) → sum n ≡ triangle n
same-sum zero = refl
same-sum (suc n) rewrite same-sum n = refl
