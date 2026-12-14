module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Structural induction recurses on an immediate part of its argument, and
-- mathematical induction steps from n to suc n. Well-founded induction may
-- recurse on any value that is smaller in a well-founded order. Agda sees
-- it as structural recursion on a proof of accessibility.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infix 4 _≤_ _<_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-trans : ∀ {k m n} → k ≤ m → m ≤ n → k ≤ n
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- A value is accessible when every smaller value is. The proof is a tree
-- whose branches name the smaller values, so recursion along it ends.
data Acc (n : Nat) : Set where
  acc : (∀ m → m < n → Acc m) → Acc n

-- Every natural is accessible: < is well founded. The helper recurses
-- structurally on the bound n.
below : ∀ n m → m < n → Acc m
below (suc n) m (s≤s m≤n) = acc λ k k<m → below n k (≤-trans k<m m≤n)

wf : ∀ n → Acc n
wf n = acc (below n)

-- Strong induction follows: to prove P n, assume P for all smaller values.
induction : (P : Nat → Set) → (∀ n → (∀ m → m < n → P m) → P n) → ∀ n → P n
induction P step n = go n (wf n)
  where
  go : ∀ n → Acc n → P n
  go n (acc smaller) = step n λ m m<n → go m (smaller m m<n)

-- Division by repeated subtraction. The recursive call is on n - suc d,
-- which is not a structural part of n, but it is smaller.
data Order (m n : Nat) : Set where
  less    : m < n → Order m n
  geq     : n ≤ m → Order m n

compare : ∀ m n → Order m n
compare m       zero    = geq z≤n
compare zero    (suc n) = less (s≤s z≤n)
compare (suc m) (suc n) with compare m n
... | less p = less (s≤s p)
... | geq p  = geq (s≤s p)

monus-≤ : ∀ n d → n - d ≤ n
monus-≤ n       zero    = ≤-refl n
monus-≤ zero    (suc d) = z≤n
monus-≤ (suc n) (suc d) = ≤-step (monus-≤ n d)

shrinks : ∀ n d → suc d ≤ n → n - suc d < n
shrinks (suc n) d (s≤s _) = s≤s (monus-≤ n d)

record Division : Set where
  constructor _rem_
  field
    quotient remainder : Nat
open Division using (quotient; remainder)

-- Divide n by suc d, so the divisor is never zero.
divide : ∀ n d → Acc n → Division
divide n d (acc smaller) with compare n (suc d)
... | less _ = 0 rem n
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r = suc q rem r

-- Both theorems are proved by well-founded induction: the same recursion
-- on the accessibility proof.
+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

restore : ∀ {d n} → d ≤ n → d + (n - d) ≡ n
restore z≤n     = refl
restore (s≤s p) = cong suc (restore p)

-- The quotient and remainder rebuild the dividend.
divides : ∀ n d (a : Acc n) → let x = divide n d a in
          quotient x * suc d + remainder x ≡ n
divides n d (acc smaller) with compare n (suc d)
... | less _ = refl
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
                | divides (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r | rebuilt =
  trans (+-assoc (suc d) (q * suc d) r) (trans (cong (suc d +_) rebuilt) (restore p))

-- The remainder is smaller than the divisor.
bounded : ∀ n d (a : Acc n) → remainder (divide n d a) < suc d
bounded n d (acc smaller) with compare n (suc d)
... | less p = p
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
                | bounded (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r | small = small

_div_ _mod_ : Nat → Nat → Nat
n div zero    = zero
n div suc d   = quotient (divide n d (wf n))
n mod zero    = n
n mod suc d   = remainder (divide n d (wf n))

-- 17 = 3 · 5 + 2.
quotient-17 : 17 div 5 ≡ 3
quotient-17 = refl

remainder-17 : 17 mod 5 ≡ 2
remainder-17 = refl
