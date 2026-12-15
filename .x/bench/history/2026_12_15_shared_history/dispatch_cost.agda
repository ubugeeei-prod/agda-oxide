{-# OPTIONS --safe --without-K #-}

module dispatch_cost where

open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Four dispatches per cycle, including a full miss and one direct
-- saving. That saving reaches an inclusive prefix in the ordered case.
visits : Nat → Nat → Nat
visits slots prefix = 3 * slots + prefix

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

identity : ∀ a → a + zero ≡ a
identity zero = refl
identity (suc a) rewrite identity a = refl

common : ∀ n → visits n n ≡ 4 * n
common n rewrite identity n | assoc n (n + n) n | assoc n n n = refl

-- A full traversal of the 31-way fixture enters the dispatch once
-- per event. Per-slot clocks also touch all 31 counters on each event.
dispatches : 65536 * 4 ≡ 262144
dispatches = refl

independent : 65536 * visits 31 31 ≡ 8126464
independent = refl
