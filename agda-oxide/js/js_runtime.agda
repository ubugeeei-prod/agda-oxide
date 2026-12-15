{-# OPTIONS --safe --without-K #-}

module js_runtime where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

------------------------------------------------------------------------
-- Naturals as numbers and bigints

-- `$nat` holds a natural up to 2⁵³ − 1 as a number and a larger one as a
-- bigint. Code below models the two as constructors and shows that the
-- representation reads back as the natural. Normalising is also injective,
-- so a natural has exactly one representation and `===` on normalised
-- values decides equality. Finally, the fast path of `$natAdd` agrees with
-- normalising the sum: it keeps the sum of two numbers as a number when
-- the sum is at most the limit. The boundaries are checked on examples.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (_+_; _<_)

max-safe : Nat
max-safe = 9007199254740991

data Js-nat : Set where
  number bigint : Nat → Js-nat

pick : Bool → Nat → Js-nat
pick true n = number n
pick false n = bigint n

normalise : Nat → Js-nat
normalise n = pick (n < suc max-safe) n

read : Js-nat → Nat
read (number n) = n
read (bigint n) = n

read-pick : (b : Bool) (n : Nat) → read (pick b n) ≡ n
read-pick true n = refl
read-pick false n = refl

read-normalise : (n : Nat) → read (normalise n) ≡ n
read-normalise n = read-pick (n < suc max-safe) n

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

normalise-injective : (m n : Nat) → normalise m ≡ normalise n → m ≡ n
normalise-injective m n p =
  trans (sym (read-normalise m)) (trans (cong read p) (read-normalise n))

-- `$natAdd` on two numbers: the sum if it is at most the limit, else the
-- bigint path, which normalises.
add-path : Bool → Nat → Js-nat
add-path true s = number s
add-path false s = normalise s

nat-add : Nat → Nat → Js-nat
nat-add a b = add-path (a + b < suc max-safe) (a + b)

add-path-agrees : (b : Bool) (s : Nat) → b ≡ (s < suc max-safe) →
                  add-path b s ≡ normalise s
add-path-agrees true s p = cong (λ c → pick c s) p
add-path-agrees false s p = refl

nat-add-normalised : (a b : Nat) → nat-add a b ≡ normalise (a + b)
nat-add-normalised a b = add-path-agrees (a + b < suc max-safe) (a + b) refl

largest-number : normalise max-safe ≡ number max-safe
largest-number = refl

smallest-bigint : normalise (suc max-safe) ≡ bigint 9007199254740992
smallest-bigint = refl

sum-crosses : nat-add max-safe 1 ≡ bigint 9007199254740992
sum-crosses = refl
