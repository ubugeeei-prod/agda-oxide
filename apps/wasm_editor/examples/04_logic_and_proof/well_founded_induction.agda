module well_founded_induction where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Structural induction recurses on an immediate part of its argument, and
-- mathematical induction steps from n to suc n. Well-founded induction may
-- recurse on any value that is smaller in a well-founded order. Agda sees
-- it as structural recursion on a proof of accessibility.
--
-- This module defines accessibility for any relation, proves < on the
-- naturals well founded, and builds new well-founded orders from it: the
-- inverse image under a measure and the lexicographic order on pairs.
-- Three functions use them: division by repeated subtraction, Euclid's
-- algorithm (proved to compute the greatest common divisor), and
-- Ackermann's function (proved to exceed its second argument).

------------------------------------------------------------------------
-- Equality and order

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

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

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero    n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

------------------------------------------------------------------------
-- Accessibility and well-foundedness, for any relation

-- x is accessible when every smaller value is. The proof is a tree whose
-- branches name the smaller values, so recursion along it ends.
data Acc {A : Set} (_≺_ : A → A → Set) (x : A) : Set where
  acc : (∀ y → y ≺ x → Acc _≺_ y) → Acc _≺_ x

WellFounded : {A : Set} → (A → A → Set) → Set
WellFounded {A} _≺_ = ∀ x → Acc _≺_ x

-- Well-founded induction: to prove P x, assume P for all smaller values.
wf-induction : ∀ {A : Set} {_≺_ : A → A → Set} → WellFounded _≺_ →
               (P : A → Set) → (∀ x → (∀ y → y ≺ x → P y) → P x) → ∀ x → P x
wf-induction {A} {_≺_} wf P step x = go x (wf x)
  where
    go : ∀ x → Acc _≺_ x → P x
    go x (acc smaller) = step x λ y y≺x → go y (smaller y y≺x)

-- The naturals: every number is accessible. The helper recurses
-- structurally on the bound n.
below : ∀ n m → m < n → Acc _<_ m
below (suc n) m (s≤s m≤n) = acc λ k k<m → below n k (≤-trans k<m m≤n)

<-wf : WellFounded _<_
<-wf n = acc (below n)

-- The inverse image: comparing values by a natural-number measure.
measure-wf : ∀ {A : Set} (f : A → Nat) → WellFounded (λ x y → f x < f y)
measure-wf {A} f x = go x (<-wf (f x))
  where
    go : ∀ x → Acc _<_ (f x) → Acc (λ x y → f x < f y) x
    go x (acc smaller) = acc λ y fy<fx → go y (smaller (f y) fy<fx)

-- The lexicographic order on pairs: the first components decrease, or
-- they agree and the second components decrease.
_×_ : Set → Set → Set
A × B = Σ A λ _ → B

data _<ₗ_ : Nat × Nat → Nat × Nat → Set where
  left  : ∀ {m n m′ n′} → m < m′ → (m , n) <ₗ (m′ , n′)
  right : ∀ {m n n′}    → n < n′ → (m , n) <ₗ (m , n′)

lex-acc   : ∀ {m n} → Acc _<_ m → Acc _<_ n → Acc _<ₗ_ (m , n)
lex-below : ∀ {m n} → Acc _<_ m → Acc _<_ n → ∀ p → p <ₗ (m , n) → Acc _<ₗ_ p

lex-acc am an = acc (lex-below am an)

-- A smaller first component restarts the second; otherwise the second
-- component's accessibility proof shrinks while the first is unchanged.
lex-below (acc am) an (m′ , n′) (left m′<m) = lex-acc (am m′ m′<m) (<-wf n′)
lex-below am (acc an) (_ , n′) (right n′<n) = lex-acc am (an n′ n′<n)

lex-wf : WellFounded _<ₗ_
lex-wf (m , n) = lex-acc (<-wf m) (<-wf n)

------------------------------------------------------------------------
-- Arithmetic used below

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

restore : ∀ {d n} → d ≤ n → d + (n - d) ≡ n
restore z≤n     = refl
restore (s≤s p) = cong suc (restore p)

monus-≤ : ∀ n d → n - d ≤ n
monus-≤ n       zero    = ≤-refl n
monus-≤ zero    (suc d) = z≤n
monus-≤ (suc n) (suc d) = ≤-step (monus-≤ n d)

*-distribʳ-+ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ-+ zero    n p = refl
*-distribʳ-+ (suc m) n p = trans (cong (p +_) (*-distribʳ-+ m n p)) (sym (+-assoc p (m * p) (n * p)))

0-monus : ∀ n → 0 - n ≡ 0
0-monus zero    = refl
0-monus (suc n) = refl

+-monus : ∀ d a b → (d + a) - (d + b) ≡ a - b
+-monus zero    a b = refl
+-monus (suc d) a b = +-monus d a b

*-distribʳ-monus : ∀ k j d → (k - j) * d ≡ k * d - j * d
*-distribʳ-monus k       zero    d = refl
*-distribʳ-monus zero    (suc j) d = sym (0-monus (d + j * d))
*-distribʳ-monus (suc k) (suc j) d = trans (*-distribʳ-monus k j d) (sym (+-monus d (k * d) (j * d)))

data Order (m n : Nat) : Set where
  less : m < n → Order m n
  geq  : n ≤ m → Order m n

compare : ∀ m n → Order m n
compare m       zero    = geq z≤n
compare zero    (suc n) = less (s≤s z≤n)
compare (suc m) (suc n) with compare m n
... | less p = less (s≤s p)
... | geq p  = geq (s≤s p)

------------------------------------------------------------------------
-- Division by repeated subtraction. The recursive call is on n - suc d,
-- which is not a structural part of n, but it is smaller.

shrinks : ∀ n d → suc d ≤ n → n - suc d < n
shrinks (suc n) d (s≤s _) = s≤s (monus-≤ n d)

record Division : Set where
  constructor _rem_
  field
    quotient remainder : Nat
open Division using (quotient; remainder)

-- Divide n by suc d, so the divisor is never zero.
divide : ∀ n d → Acc _<_ n → Division
divide n d (acc smaller) with compare n (suc d)
... | less _ = 0 rem n
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r = suc q rem r

-- The quotient and remainder rebuild the dividend.
divides : ∀ n d (a : Acc _<_ n) → let x = divide n d a in
          quotient x * suc d + remainder x ≡ n
divides n d (acc smaller) with compare n (suc d)
... | less _ = refl
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
                | divides (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r | rebuilt =
  trans (+-assoc (suc d) (q * suc d) r) (trans (cong (suc d +_) rebuilt) (restore p))

-- The remainder is smaller than the divisor.
bounded : ∀ n d (a : Acc _<_ n) → remainder (divide n d a) < suc d
bounded n d (acc smaller) with compare n (suc d)
... | less p = p
... | geq p  with divide (n - suc d) d (smaller _ (shrinks n d p))
                | bounded (n - suc d) d (smaller _ (shrinks n d p))
...   | q rem r | small = small

_div_ _mod_ : Nat → Nat → Nat
n div zero    = zero
n div suc d   = quotient (divide n d (<-wf n))
n mod zero    = n
n mod suc d   = remainder (divide n d (<-wf n))

------------------------------------------------------------------------
-- Euclid's algorithm by subtraction, recursing on the measure m + n

infix 4 _∣_
_∣_ : Nat → Nat → Set
d ∣ n = Σ Nat λ k → k * d ≡ n

∣-+ : ∀ {d m n} → d ∣ m → d ∣ n → d ∣ m + n
∣-+ {d} (a , refl) (b , refl) = a + b , *-distribʳ-+ a b d

∣-monus : ∀ {d m n} → d ∣ m → d ∣ n → d ∣ n - m
∣-monus {d} (a , refl) (b , refl) = b - a , *-distribʳ-monus b a d

∣-0 : ∀ d → d ∣ 0
∣-0 d = 0 , refl

-- g is a greatest common divisor of m and n: it divides both, and every
-- common divisor divides it.
record GCD (m n g : Nat) : Set where
  constructor is-gcd
  field
    left-divides  : g ∣ m
    right-divides : g ∣ n
    greatest      : ∀ d → d ∣ m → d ∣ n → d ∣ g

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

<⇒≤ : ∀ {a b} → a < b → a ≤ b
<⇒≤ (s≤s p) = ≤-step p

≤-+ˡ : ∀ n m → n ≤ m + n
≤-+ˡ n zero    = ≤-refl n
≤-+ˡ n (suc m) = ≤-step (≤-+ˡ n m)

-- The measure decreases on both recursive calls.
Size : Nat × Nat → Nat
Size (m , n) = m + n

steps-left : ∀ m n → suc m ≤ suc n → Size (suc m , suc n - suc m) < Size (suc m , suc n)
steps-left m n p = subst (λ k → suc k ≤ suc m + suc n) (sym (restore p))
                         (s≤s (≤-+ˡ (suc n) m))

steps-right : ∀ m n → suc n ≤ suc m → Size (suc m - suc n , suc n) < Size (suc m , suc n)
steps-right m n p =
  subst (_≤ suc m + suc n) (sym (cong suc (trans (+-comm (suc m - suc n) (suc n)) (restore p))))
        (s≤s (subst (suc m ≤_) (sym (+-suc m n)) (s≤s (≤-+ʳ m n))))

gcd′ : ∀ p → Acc (λ x y → Size x < Size y) p → Nat
gcd′ (zero  , n)     _ = n
gcd′ (suc m , zero)  _ = suc m
gcd′ (suc m , suc n) (acc smaller) with compare m n
... | geq n≤m  = gcd′ (suc m - suc n , suc n) (smaller _ (steps-right m n (s≤s n≤m)))
... | less m<n = gcd′ (suc m , suc n - suc m) (smaller _ (steps-left m n (s≤s (<⇒≤ m<n))))

gcd : Nat → Nat → Nat
gcd m n = gcd′ (m , n) (measure-wf Size (m , n))

-- Subtracting the smaller argument keeps the common divisors.
gcd-step-right : ∀ {m n g} → n ≤ m → GCD (m - n) n g → GCD m n g
gcd-step-right {m} {n} n≤m (is-gcd g∣m-n g∣n great) =
  is-gcd (subst (_ ∣_) (trans (+-comm (m - n) n) (restore n≤m)) (∣-+ g∣m-n g∣n))
         g∣n
         (λ d d∣m d∣n → great d (∣-monus d∣n d∣m) d∣n)

gcd-step-left : ∀ {m n g} → m ≤ n → GCD m (n - m) g → GCD m n g
gcd-step-left m≤n (is-gcd g∣m g∣n-m great) =
  is-gcd g∣m
         (subst (_ ∣_) (restore m≤n) (∣-+ g∣m g∣n-m))
         (λ d d∣m d∣n → great d d∣m (∣-monus d∣m d∣n))

-- Correctness, by the same well-founded recursion.
gcd′-correct : ∀ p a → GCD (fst p) (snd p) (gcd′ p a)
gcd′-correct (zero , n) _ = is-gcd (∣-0 n) (1 , +-zero n) (λ d _ dn → dn)
gcd′-correct (suc m , zero) _ = is-gcd (1 , +-zero (suc m)) (∣-0 (suc m)) (λ d dm _ → dm)
gcd′-correct (suc m , suc n) (acc smaller) with compare m n
... | geq n≤m  = gcd-step-right (s≤s n≤m)
                   (gcd′-correct (suc m - suc n , suc n) (smaller _ (steps-right m n (s≤s n≤m))))
... | less m<n = gcd-step-left (s≤s (<⇒≤ m<n))
                   (gcd′-correct (suc m , suc n - suc m) (smaller _ (steps-left m n (s≤s (<⇒≤ m<n)))))

gcd-correct : ∀ m n → GCD m n (gcd m n)
gcd-correct m n = gcd′-correct (m , n) (measure-wf Size (m , n))

------------------------------------------------------------------------
-- Ackermann's function, by recursion on the lexicographic order

ack′ : ∀ p → Acc _<ₗ_ p → Nat
ack′ (zero  , n)     _             = suc n
ack′ (suc m , zero)  (acc smaller) = ack′ (m , 1) (smaller _ (left (≤-refl (suc m))))
ack′ (suc m , suc n) (acc smaller) =
  ack′ (m , ack′ (suc m , n) (smaller _ (right (≤-refl (suc n)))))
       (smaller _ (left (≤-refl (suc m))))

ack : Nat → Nat → Nat
ack m n = ack′ (m , n) (lex-wf (m , n))

-- Ackermann's function exceeds its second argument.
ack′-grows : ∀ p a → snd p < ack′ p a
ack′-grows (zero  , n)     _             = ≤-refl (suc n)
ack′-grows (suc m , zero)  (acc smaller) =
  ≤-trans (s≤s z≤n) (<⇒≤ (ack′-grows (m , 1) (smaller _ (left (≤-refl (suc m))))))
ack′-grows (suc m , suc n) (acc smaller) =
  ≤-trans (s≤s inner) (ack′-grows (m , k) (smaller _ (left (≤-refl (suc m)))))
  where
    k = ack′ (suc m , n) (smaller _ (right (≤-refl (suc n))))
    inner : suc n ≤ k
    inner = ack′-grows (suc m , n) (smaller _ (right (≤-refl (suc n))))

ack-grows : ∀ m n → n < ack m n
ack-grows m n = ack′-grows (m , n) (lex-wf (m , n))

------------------------------------------------------------------------
-- Examples

-- 17 = 3 · 5 + 2.
quotient-17 : 17 div 5 ≡ 3
quotient-17 = refl

remainder-17 : 17 mod 5 ≡ 2
remainder-17 = refl

gcd-84-36 : gcd 84 36 ≡ 12
gcd-84-36 = refl

ack-2-3 : ack 2 3 ≡ 9
ack-2-3 = refl
