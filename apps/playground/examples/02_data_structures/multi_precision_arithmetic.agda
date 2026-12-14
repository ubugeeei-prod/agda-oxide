module multi_precision_arithmetic where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Multi-precision natural numbers: little-endian lists of limbs in any
-- base B ≥ 2, with the schoolbook algorithms.
--
-- Proved for every base and all inputs, against the naturals that the
-- limbs denote (⟦_⟧):
-- * addition with carry is correct, and keeps every limb a digit when
--   the inputs' limbs are digits (the carry stays at most 1);
-- * multiplication by a limb and schoolbook multiplication are
--   correct, and keep limbs digits (the carry stays below B);
-- * short division by any positive number returns a quotient and a
--   remainder with ⟦q⟧ · k + r = ⟦xs⟧ and r < k;
-- * conversion from a natural number and removal of leading zero limbs
--   preserve the value.
-- Subtraction and division by a multi-limb divisor are not included.
-- The decimal and binary examples at the end are computed, including
-- 2^64 · 2^64 = 2^128 limb by limb.

------------------------------------------------------------------------
-- Equality and the arithmetic of the naturals

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 3 ¬_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

infixr 1 _⊎_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

infixr 2 _×_

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

swap-middle : ∀ p q r → p + (q + r) ≡ q + (p + r)
swap-middle p q r =
  p + (q + r) ≡⟨ sym (+-assoc p q r) ⟩
  (p + q) + r ≡⟨ cong (_+ r) (+-comm p q) ⟩
  (q + p) + r ≡⟨ +-assoc q p r ⟩
  q + (p + r) ∎

+-cancelˡ : ∀ a {b c} → a + b ≡ a + c → b ≡ c
+-cancelˡ zero    p = p
+-cancelˡ (suc a) p = +-cancelˡ a (suc-injective p)

+-cancelʳ : ∀ {a b} c → a + c ≡ b + c → a ≡ b
+-cancelʳ {a} {b} c p = +-cancelˡ c (trans (+-comm c a) (trans p (+-comm b c)))

*-zeroʳ : ∀ n → n * 0 ≡ 0
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n = cong suc (
  n + m * suc n   ≡⟨ cong (n +_) (*-suc m n) ⟩
  n + (m + m * n) ≡⟨ sym (+-assoc n m (m * n)) ⟩
  (n + m) + m * n ≡⟨ cong (_+ m * n) (+-comm n m) ⟩
  (m + n) + m * n ≡⟨ +-assoc m n (m * n) ⟩
  m + (n + m * n) ∎)

*-identityʳ : ∀ n → n * 1 ≡ n
*-identityʳ n = trans (*-suc n 0) (trans (cong (n +_) (*-zeroʳ n)) (+-identityʳ n))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

*-distribʳ : ∀ a b c → (a + b) * c ≡ a * c + b * c
*-distribʳ zero    b c = refl
*-distribʳ (suc a) b c = trans (cong (c +_) (*-distribʳ a b c)) (sym (+-assoc c (a * c) (b * c)))

*-distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
*-distribˡ a b c =
  a * (b + c)   ≡⟨ *-comm a (b + c) ⟩
  (b + c) * a   ≡⟨ *-distribʳ b c a ⟩
  b * a + c * a ≡⟨ cong₂ _+_ (*-comm b a) (*-comm c a) ⟩
  a * b + a * c ∎

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c = trans (*-distribʳ b (a * b) c) (cong (b * c +_) (*-assoc a b c))

-- The order on the naturals.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

infix 4 _≤_ _<_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
≤-pred (s≤s p) = p

<-irrefl : ∀ {n} → ¬ n < n
<-irrefl {suc n} (s≤s p) = <-irrefl p

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero    n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

≤-+ˡ : ∀ m n → n ≤ m + n
≤-+ˡ m n = subst (n ≤_) (+-comm n m) (≤-+ʳ n m)

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ {b = b} z≤n q = ≤-trans q (≤-+ˡ b _)
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

*-mono-≤ : ∀ {a b} c → a ≤ b → a * c ≤ b * c
*-mono-≤ c z≤n     = z≤n
*-mono-≤ c (s≤s p) = +-mono-≤ (≤-refl {c}) (*-mono-≤ c p)

-- A comparison that returns the difference.
data Compare (m n : Nat) : Set where
  less    : ∀ k → n ≡ m + suc k → Compare m n
  equal   : m ≡ n → Compare m n
  greater : ∀ k → m ≡ n + suc k → Compare m n

compare : ∀ m n → Compare m n
compare zero    zero    = equal refl
compare zero    (suc n) = less n refl
compare (suc m) zero    = greater m refl
compare (suc m) (suc n) with compare m n
... | less k p    = less k (cong suc p)
... | equal p     = equal (cong suc p)
... | greater k p = greater k (cong suc p)

≤-split : ∀ {m n} → m ≤ n → Σ Nat (λ k → n ≡ m + k)
≤-split {n = n} z≤n = n , refl
≤-split (s≤s p) with ≤-split p
... | k , e = k , cong suc e

≤-or-> : ∀ m n → (m ≤ n) ⊎ (n < m)
≤-or-> zero    n       = inj₁ z≤n
≤-or-> (suc m) zero    = inj₂ (s≤s z≤n)
≤-or-> (suc m) (suc n) with ≤-or-> m n
... | inj₁ p = inj₁ (s≤s p)
... | inj₂ p = inj₂ (s≤s p)

-- Multiplication is cancellative for a nonzero factor.
*-cancelʳ : ∀ {a b} c → a * suc c ≡ b * suc c → a ≡ b
*-cancelʳ {zero}  {zero}  c p = refl
*-cancelʳ {zero}  {suc b} c ()
*-cancelʳ {suc a} {zero}  c ()
*-cancelʳ {suc a} {suc b} c p = cong suc (*-cancelʳ c (+-cancelˡ (suc c) p))

------------------------------------------------------------------------
-- Divisibility

infix 4 _∣_

-- d divides n when n is a multiple of d.
_∣_ : Nat → Nat → Set
d ∣ n = Σ Nat (λ q → q * d ≡ n)

∣-refl : ∀ {n} → n ∣ n
∣-refl {n} = 1 , +-identityʳ n

1∣ : ∀ n → 1 ∣ n
1∣ n = n , *-identityʳ n

∣0 : ∀ d → d ∣ 0
∣0 d = 0 , refl

∣-trans : ∀ {a b c} → a ∣ b → b ∣ c → a ∣ c
∣-trans {a} (p , refl) (q , refl) = q * p , *-assoc q p a

∣-+ : ∀ {d m n} → d ∣ m → d ∣ n → d ∣ m + n
∣-+ {d} (p , refl) (q , refl) = p + q , *-distribʳ p q d

∣-*ˡ : ∀ {d} m {n} → d ∣ n → d ∣ m * n
∣-*ˡ {d} m (q , refl) = m * q , *-assoc m q d

∣-*ʳ : ∀ {d} m {n} → d ∣ n → d ∣ n * m
∣-*ʳ {d} m {n} p = subst (d ∣_) (*-comm m n) (∣-*ˡ m p)

∣-self-* : ∀ m n → n ∣ m * n
∣-self-* m n = m , refl

-- Monus distributes over multiplication.
∸-+ : ∀ a b c → (a + b) - (a + c) ≡ b - c
∸-+ zero    b c = refl
∸-+ (suc a) b c = ∸-+ a b c

*-distrib-∸ : ∀ a b c → (a - b) * c ≡ a * c - b * c
*-distrib-∸ a       zero    c = refl
*-distrib-∸ zero    (suc b) c = sym (zero-∸ (c + b * c))
  where
    zero-∸ : ∀ n → 0 - n ≡ 0
    zero-∸ zero    = refl
    zero-∸ (suc n) = refl
*-distrib-∸ (suc a) (suc b) c = trans (*-distrib-∸ a b c) (sym (∸-+ c (a * c) (b * c)))

+-∸ : ∀ m n → (m + n) - m ≡ n
+-∸ zero    n = refl
+-∸ (suc m) n = +-∸ m n

-- If d divides m and m + n, it divides n.
∣-cancel : ∀ {d m n} → d ∣ m → d ∣ m + n → d ∣ n
∣-cancel {d} {m} {n} (p , refl) (q , e) = q - p , (
  (q - p) * d         ≡⟨ *-distrib-∸ q p d ⟩
  q * d - p * d       ≡⟨ cong (_- p * d) e ⟩
  (p * d + n) - p * d ≡⟨ +-∸ (p * d) n ⟩
  n ∎)

-- A divisor of a positive number is at most that number.
∣-≤ : ∀ {d n} → d ∣ suc n → d ≤ suc n
∣-≤ {d} (zero  , ())
∣-≤ {d} (suc q , e) = subst (d ≤_) e (≤-+ʳ d (q * d))

-- Only 1 divides 1.
∣1 : ∀ {d} → d ∣ 1 → d ≡ 1
∣1 {zero}  (q , e) = ⊥-elim (zero≢one (trans (sym (*-zeroʳ q)) e))
  where
    zero≢one : ¬ (0 ≡ 1)
    zero≢one ()
∣1 {suc zero}    p = refl
∣1 {suc (suc d)} p with ∣-≤ p
... | s≤s ()
------------------------------------------------------------------------
-- Division with remainder

-- n = r + q · (suc d) with r < suc d.
record DivMod (n d : Nat) : Set where
  constructor divmod
  field
    quotient  : Nat
    remainder : Nat
    bounded   : remainder < suc d
    equation  : n ≡ remainder + quotient * suc d

≤→<⊎≡ : ∀ {m n} → m ≤ n → (m < n) ⊎ (m ≡ n)
≤→<⊎≡ {zero}  {zero}  z≤n = inj₂ refl
≤→<⊎≡ {zero}  {suc n} z≤n = inj₁ (s≤s z≤n)
≤→<⊎≡ (s≤s p) with ≤→<⊎≡ p
... | inj₁ q = inj₁ (s≤s q)
... | inj₂ q = inj₂ (cong suc q)

divide : ∀ n d → DivMod n d
divide zero    d = divmod 0 0 (s≤s z≤n) refl
divide (suc n) d with divide n d
... | divmod q r r<d e with ≤→<⊎≡ (≤-pred r<d)
...   | inj₁ r<d′ = divmod q (suc r) (s≤s r<d′) (cong suc e)
...   | inj₂ refl = divmod (suc q) 0 (s≤s z≤n) (cong suc e)

*-mono₂ : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
*-mono₂ {a} {b} {c} {d} p q =
  ≤-trans (*-mono-≤ c p) (subst₂ _≤_ (*-comm c b) (*-comm d b) (*-mono-≤ b q))
  where
    subst₂ : ∀ {A B : Set} (R : A → B → Set) {x y u v} → x ≡ y → u ≡ v → R x u → R y v
    subst₂ R refl refl r = r

------------------------------------------------------------------------
-- Rearranging sums

-- (a + b) + (c + d) = (a + c) + (b + d)
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d =
  (a + b) + (c + d) ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d)) ≡⟨ cong (a +_) (swap-middle b c d) ⟩
  a + (c + (b + d)) ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d) ∎

------------------------------------------------------------------------
-- Natural numbers as lists of limbs

data All (P : Nat → Set) : List Nat → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

-- Little-endian limbs in base B = d + 1, for any d ≥ 1.
module Limbs (d′ : Nat) where
  d : Nat
  d = suc d′

  B : Nat
  B = suc d

  -- The number a list of limbs denotes.
  ⟦_⟧ : List Nat → Nat
  ⟦ []     ⟧ = 0
  ⟦ x ∷ xs ⟧ = x + ⟦ xs ⟧ * B

  -- Every limb is a digit of the base.
  Valid : List Nat → Set
  Valid = All (_< B)

  -- One step of a digit loop: s = r + q · B with r < B.
  digit-step : ∀ {c x y r q} X Y → c + x + y ≡ r + q * B →
               r + (q + X + Y) * B ≡ c + (x + X * B) + (y + Y * B)
  digit-step {c} {x} {y} {r} {q} X Y e =
    r + (q + X + Y) * B                  ≡⟨ cong (r +_) (*-distribʳ (q + X) Y B) ⟩
    r + ((q + X) * B + Y * B)            ≡⟨ cong (λ z → r + (z + Y * B)) (*-distribʳ q X B) ⟩
    r + ((q * B + X * B) + Y * B)        ≡⟨ sym (+-assoc r (q * B + X * B) (Y * B)) ⟩
    (r + (q * B + X * B)) + Y * B        ≡⟨ cong (_+ Y * B) (sym (+-assoc r (q * B) (X * B))) ⟩
    ((r + q * B) + X * B) + Y * B        ≡⟨ cong (λ z → (z + X * B) + Y * B) (sym e) ⟩
    ((c + x + y) + X * B) + Y * B        ≡⟨ cong (λ z → (z + X * B) + Y * B) (+-assoc c x y) ⟩
    ((c + (x + y)) + X * B) + Y * B      ≡⟨ cong (_+ Y * B) (+-assoc c (x + y) (X * B)) ⟩
    (c + ((x + y) + X * B)) + Y * B      ≡⟨ +-assoc c ((x + y) + X * B) (Y * B) ⟩
    c + (((x + y) + X * B) + Y * B)      ≡⟨ cong (c +_) (+-assoc (x + y) (X * B) (Y * B)) ⟩
    c + ((x + y) + (X * B + Y * B))      ≡⟨ cong (c +_) (interchange x y (X * B) (Y * B)) ⟩
    c + ((x + X * B) + (y + Y * B))      ≡⟨ sym (+-assoc c (x + X * B) (y + Y * B)) ⟩
    c + (x + X * B) + (y + Y * B) ∎

  ----------------------------------------------------------------------
  -- Addition with carry

  addc : Nat → List Nat → List Nat → List Nat
  addc c       (x ∷ xs) (y ∷ ys) with divide (c + x + y) d
  ... | divmod q r _ _ = r ∷ addc q xs ys
  addc c       (x ∷ xs) []       with divide (c + x) d
  ... | divmod q r _ _ = r ∷ addc q xs []
  addc c       []       (y ∷ ys) with divide (c + y) d
  ... | divmod q r _ _ = r ∷ addc q [] ys
  addc zero    []       []       = []
  addc (suc c) []       []       = suc c ∷ []

  add : List Nat → List Nat → List Nat
  add = addc 0

  addc-correct : ∀ c xs ys → ⟦ addc c xs ys ⟧ ≡ c + ⟦ xs ⟧ + ⟦ ys ⟧
  addc-correct c       (x ∷ xs) (y ∷ ys) with divide (c + x + y) d
  ... | divmod q r _ e =
        trans (cong (λ z → r + z * B) (addc-correct q xs ys)) (digit-step {c} {x} {y} {r} {q} ⟦ xs ⟧ ⟦ ys ⟧ e)
  addc-correct c       (x ∷ xs) []       with divide (c + x) d
  ... | divmod q r _ e =
        trans (cong (λ z → r + z * B) (addc-correct q xs []))
              (digit-step {c} {x} {0} {r} {q} ⟦ xs ⟧ 0 (trans (+-identityʳ (c + x)) e))
  addc-correct c       []       (y ∷ ys) with divide (c + y) d
  ... | divmod q r _ e =
        trans (cong (λ z → r + z * B) (addc-correct q [] ys))
              (digit-step {c} {0} {y} {r} {q} 0 ⟦ ys ⟧ (trans (cong (_+ y) (+-identityʳ c)) e))
  addc-correct zero    []       []       = refl
  addc-correct (suc c) []       []       = sym (+-identityʳ (suc c + 0))

  add-correct : ∀ xs ys → ⟦ add xs ys ⟧ ≡ ⟦ xs ⟧ + ⟦ ys ⟧
  add-correct = addc-correct 0

  -- The carry stays at most 1, so every limb of a sum is a digit.
  two-digit-quotient : ∀ {s r q} → s < B + B → s ≡ r + q * B → q ≤ 1
  two-digit-quotient {q = zero}        _ _ = z≤n
  two-digit-quotient {q = suc zero}    _ _ = s≤s z≤n
  two-digit-quotient {s} {r} {suc (suc q)} s<2B e =
    ⊥-elim (<-irrefl (≤-trans s<2B (subst (B + B ≤_) (sym e) big)))
    where
      big : B + B ≤ r + suc (suc q) * B
      big = ≤-trans (+-mono-≤ (≤-refl {B}) (≤-+ʳ B (q * B))) (≤-+ˡ r (suc (suc q) * B))

  sum<2B : ∀ {c x y} → c ≤ 1 → x < B → y < B → c + x + y < B + B
  sum<2B {c} {x} {y} c≤1 x<B y<B =
    subst (_≤ B + B) (+-suc (c + x) y) (+-mono-≤ (≤-trans (+-mono-≤ c≤1 (≤-refl {x})) x<B) y<B)

  addc-valid : ∀ {c xs ys} → c ≤ 1 → Valid xs → Valid ys → Valid (addc c xs ys)
  addc-valid {zero}  {[]}     {[]}     _ [] [] = []
  addc-valid {suc c} {[]}     {[]}     (s≤s z≤n) [] [] = s≤s (s≤s z≤n) ∷ []
  addc-valid {c}     {x ∷ xs} {y ∷ ys} c≤1 (x<B ∷ vx) (y<B ∷ vy) with divide (c + x + y) d
  ... | divmod q r r<B e = r<B ∷ addc-valid (two-digit-quotient (sum<2B c≤1 x<B y<B) e) vx vy
  addc-valid {c}     {x ∷ xs} {[]}     c≤1 (x<B ∷ vx) [] with divide (c + x) d
  ... | divmod q r r<B e =
        r<B ∷ addc-valid (two-digit-quotient (subst (_< B + B) (+-identityʳ (c + x)) (sum<2B {y = 0} c≤1 x<B (s≤s z≤n))) e) vx []
  addc-valid {c}     {[]}     {y ∷ ys} c≤1 [] (y<B ∷ vy) with divide (c + y) d
  ... | divmod q r r<B e =
        r<B ∷ addc-valid (two-digit-quotient (subst (λ z → z + y < B + B) (+-identityʳ c) (sum<2B {x = 0} c≤1 (s≤s z≤n) y<B)) e) [] vy

  ----------------------------------------------------------------------
  -- Multiplication

  -- c + k · xs, limb by limb.
  mulc : Nat → Nat → List Nat → List Nat
  mulc c       k (x ∷ xs) with divide (c + k * x) d
  ... | divmod q r _ _ = r ∷ mulc q k xs
  mulc zero    k []       = []
  mulc (suc c) k []       = suc c ∷ []

  mulc-correct : ∀ c k xs → ⟦ mulc c k xs ⟧ ≡ c + k * ⟦ xs ⟧
  mulc-correct zero    k []       = sym (*-zeroʳ k)
  mulc-correct (suc c) k []       = cong (suc c +_) (sym (*-zeroʳ k))
  mulc-correct c       k (x ∷ xs) with divide (c + k * x) d
  ... | divmod q r _ e =
    r + ⟦ mulc q k xs ⟧ * B          ≡⟨ cong (λ z → r + z * B) (mulc-correct q k xs) ⟩
    r + (q + k * ⟦ xs ⟧) * B         ≡⟨ cong (r +_) (*-distribʳ q (k * ⟦ xs ⟧) B) ⟩
    r + (q * B + k * ⟦ xs ⟧ * B)     ≡⟨ sym (+-assoc r (q * B) (k * ⟦ xs ⟧ * B)) ⟩
    (r + q * B) + k * ⟦ xs ⟧ * B     ≡⟨ cong (_+ k * ⟦ xs ⟧ * B) (sym e) ⟩
    (c + k * x) + k * ⟦ xs ⟧ * B     ≡⟨ +-assoc c (k * x) (k * ⟦ xs ⟧ * B) ⟩
    c + (k * x + k * ⟦ xs ⟧ * B)     ≡⟨ cong (λ z → c + (k * x + z)) (*-assoc k ⟦ xs ⟧ B) ⟩
    c + (k * x + k * (⟦ xs ⟧ * B))   ≡⟨ cong (c +_) (sym (*-distribˡ k x (⟦ xs ⟧ * B))) ⟩
    c + k * (x + ⟦ xs ⟧ * B) ∎

  -- Schoolbook multiplication: x · ys plus the shifted product of the
  -- remaining limbs.
  mul : List Nat → List Nat → List Nat
  mul []       ys = []
  mul (x ∷ xs) ys = add (mulc 0 x ys) (0 ∷ mul xs ys)

  mul-correct : ∀ xs ys → ⟦ mul xs ys ⟧ ≡ ⟦ xs ⟧ * ⟦ ys ⟧
  mul-correct []       ys = refl
  mul-correct (x ∷ xs) ys =
    ⟦ add (mulc 0 x ys) (0 ∷ mul xs ys) ⟧   ≡⟨ add-correct (mulc 0 x ys) (0 ∷ mul xs ys) ⟩
    ⟦ mulc 0 x ys ⟧ + ⟦ mul xs ys ⟧ * B     ≡⟨ cong₂ (λ u v → u + v * B) (mulc-correct 0 x ys) (mul-correct xs ys) ⟩
    x * Y + (X * Y) * B                     ≡⟨ cong (x * Y +_) (shuffle X Y) ⟩
    x * Y + (X * B) * Y                     ≡⟨ sym (*-distribʳ x (X * B) Y) ⟩
    (x + X * B) * Y ∎
    where
      X = ⟦ xs ⟧
      Y = ⟦ ys ⟧
      shuffle : ∀ X Y → (X * Y) * B ≡ (X * B) * Y
      shuffle X Y =
        (X * Y) * B ≡⟨ *-assoc X Y B ⟩
        X * (Y * B) ≡⟨ cong (X *_) (*-comm Y B) ⟩
        X * (B * Y) ≡⟨ sym (*-assoc X B Y) ⟩
        (X * B) * Y ∎

  -- With a digit factor and a digit carry, the carry stays a digit.
  product<B² : ∀ {c k x} → c < B → k < B → x < B → c + k * x < B * B
  product<B² {c} {k} {x} (s≤s c≤d) (s≤s k≤d) (s≤s x≤d) =
    s≤s (≤-trans (+-mono-≤ c≤d (*-mono₂ k≤d x≤d)) (+-mono-≤ (≤-refl {d}) (subst (d * d ≤_) (sym (*-suc d d)) (≤-+ˡ d (d * d)))))

  digit-quotient : ∀ {s r q} → s < B * B → s ≡ r + q * B → q < B
  digit-quotient {s} {r} {q} s<BB e with ≤-or-> B q
  ... | inj₂ q<B = q<B
  ... | inj₁ B≤q = ⊥-elim (<-irrefl (≤-trans s<BB (subst (B * B ≤_) (sym e) (≤-trans (*-mono-≤ B B≤q) (≤-+ˡ r (q * B))))))

  mulc-valid : ∀ {c k xs} → c < B → k < B → Valid xs → Valid (mulc c k xs)
  mulc-valid {zero}  {k} {[]}     _   _   [] = []
  mulc-valid {suc c} {k} {[]}     c<B _   [] = c<B ∷ []
  mulc-valid {c}     {k} {x ∷ xs} c<B k<B (x<B ∷ vx) with divide (c + k * x) d
  ... | divmod q r r<B e = r<B ∷ mulc-valid (digit-quotient (product<B² c<B k<B x<B) e) k<B vx

  mul-valid : ∀ {xs ys} → Valid xs → Valid ys → Valid (mul xs ys)
  mul-valid {[]}     []         vy = []
  mul-valid {x ∷ xs} (x<B ∷ vx) vy =
    addc-valid z≤n (mulc-valid (s≤s z≤n) x<B vy) (s≤s z≤n ∷ mul-valid vx vy)

  ----------------------------------------------------------------------
  -- Removing leading zero limbs

  cons-limb : Nat → List Nat → List Nat
  cons-limb x       (y ∷ ys) = x ∷ y ∷ ys
  cons-limb zero    []       = []
  cons-limb (suc x) []       = suc x ∷ []

  cons-limb-correct : ∀ x ys → ⟦ cons-limb x ys ⟧ ≡ x + ⟦ ys ⟧ * B
  cons-limb-correct x       (y ∷ ys) = refl
  cons-limb-correct zero    []       = refl
  cons-limb-correct (suc x) []       = refl

  normalise : List Nat → List Nat
  normalise []       = []
  normalise (x ∷ xs) = cons-limb x (normalise xs)

  normalise-correct : ∀ xs → ⟦ normalise xs ⟧ ≡ ⟦ xs ⟧
  normalise-correct []       = refl
  normalise-correct (x ∷ xs) =
    trans (cons-limb-correct x (normalise xs)) (cong (λ z → x + z * B) (normalise-correct xs))

  ----------------------------------------------------------------------
  -- Short division by a positive number

  -- Divide by k + 1, from the most significant limb down: each step
  -- divides remainder · B + limb.
  divmod-limbs : Nat → List Nat → Σ (List Nat) (λ _ → Nat)
  divmod-limbs k []       = [] , 0
  divmod-limbs k (x ∷ xs) with divmod-limbs k xs
  ... | qs , r with divide (x + r * B) k
  ...   | divmod q′ r′ _ _ = (q′ ∷ qs) , r′

  divmod-limbs-correct : ∀ k xs →
    ⟦ fst (divmod-limbs k xs) ⟧ * suc k + snd (divmod-limbs k xs) ≡ ⟦ xs ⟧
  divmod-limbs-correct k [] = refl
  divmod-limbs-correct k (x ∷ xs) with divmod-limbs k xs | divmod-limbs-correct k xs
  ... | qs , r | ih with divide (x + r * B) k
  ...   | divmod q′ r′ _ e =
    (q′ + Q * B) * D + r′          ≡⟨ cong (_+ r′) (*-distribʳ q′ (Q * B) D) ⟩
    (q′ * D + Q * B * D) + r′      ≡⟨ +-assoc (q′ * D) (Q * B * D) r′ ⟩
    q′ * D + (Q * B * D + r′)      ≡⟨ cong (q′ * D +_) (+-comm (Q * B * D) r′) ⟩
    q′ * D + (r′ + Q * B * D)      ≡⟨ sym (+-assoc (q′ * D) r′ (Q * B * D)) ⟩
    (q′ * D + r′) + Q * B * D      ≡⟨ cong (_+ Q * B * D) (+-comm (q′ * D) r′) ⟩
    (r′ + q′ * D) + Q * B * D      ≡⟨ cong (_+ Q * B * D) (sym e) ⟩
    (x + r * B) + Q * B * D        ≡⟨ +-assoc x (r * B) (Q * B * D) ⟩
    x + (r * B + Q * B * D)        ≡⟨ cong (λ z → x + (r * B + z)) (swap Q B D) ⟩
    x + (r * B + Q * D * B)        ≡⟨ cong (x +_) (sym (*-distribʳ r (Q * D) B)) ⟩
    x + (r + Q * D) * B            ≡⟨ cong (λ z → x + z * B) (trans (+-comm r (Q * D)) ih) ⟩
    x + ⟦ xs ⟧ * B ∎
    where
      D = suc k
      Q = ⟦ qs ⟧
      swap : ∀ a b c → a * b * c ≡ a * c * b
      swap a b c = trans (*-assoc a b c) (trans (cong (a *_) (*-comm b c)) (sym (*-assoc a c b)))

  divmod-limbs-bounded : ∀ k xs → snd (divmod-limbs k xs) < suc k
  divmod-limbs-bounded k [] = s≤s z≤n
  divmod-limbs-bounded k (x ∷ xs) with divmod-limbs k xs
  ... | qs , r with divide (x + r * B) k
  ...   | divmod q′ r′ r′<D _ = r′<D

  ----------------------------------------------------------------------
  -- Conversion from a natural number

  -- The fuel bounds n; each step divides by B, which shrinks n.
  limbs : (fuel n : Nat) → List Nat
  limbs zero       n = []
  limbs (suc fuel) zero = []
  limbs (suc fuel) (suc n) with divide (suc n) d
  ... | divmod q r _ _ = r ∷ limbs fuel q

  quotient<n : ∀ {n r q} → suc n ≡ r + q * B → q < suc n
  quotient<n {n} {r} {zero}  e = s≤s z≤n
  quotient<n {n} {r} {suc q} e =
    subst (suc (suc q) ≤_) (sym e) (≤-trans big (≤-+ˡ r (suc q * B)))
    where
      q≤qB : q ≤ q * B
      q≤qB = subst (q ≤_) (sym (*-suc q d)) (≤-+ʳ q (q * d))
      big : suc (suc q) ≤ suc q * B
      big = s≤s (s≤s (≤-trans q≤qB (≤-+ˡ d′ (q * B))))

  limbs-correct : ∀ fuel n → n ≤ fuel → ⟦ limbs fuel n ⟧ ≡ n
  limbs-correct zero       zero    _ = refl
  limbs-correct zero       (suc n) ()
  limbs-correct (suc fuel) zero    _ = refl
  limbs-correct (suc fuel) (suc n) (s≤s n≤f) with divide (suc n) d
  ... | divmod q r _ e =
        trans (cong (λ z → r + z * B) (limbs-correct fuel q (≤-trans (≤-pred (quotient<n e)) n≤f))) (sym e)

  limbs-valid : ∀ fuel n → Valid (limbs fuel n)
  limbs-valid zero       n = []
  limbs-valid (suc fuel) zero = []
  limbs-valid (suc fuel) (suc n) with divide (suc n) d
  ... | divmod q r r<B _ = r<B ∷ limbs-valid fuel q

  from-ℕ : Nat → List Nat
  from-ℕ n = limbs n n

  from-ℕ-correct : ∀ n → ⟦ from-ℕ n ⟧ ≡ n
  from-ℕ-correct n = limbs-correct n n ≤-refl

------------------------------------------------------------------------
-- Computed examples

module Decimal = Limbs 8
module Binary  = Limbs 0

-- 999 + 1 = 1000, with the carry rippling through.
carry : Decimal.add (9 ∷ 9 ∷ 9 ∷ []) (1 ∷ []) ≡ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []
carry = refl

1234-in-decimal : Decimal.from-ℕ 1234 ≡ 4 ∷ 3 ∷ 2 ∷ 1 ∷ []
1234-in-decimal = refl

10-in-binary : Binary.from-ℕ 10 ≡ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []
10-in-binary = refl

-- 2^64 in decimal limbs.
two⁶⁴ : List Nat
two⁶⁴ = 6 ∷ 1 ∷ 6 ∷ 1 ∷ 5 ∷ 5 ∷ 9 ∷ 0 ∷ 7 ∷ 3 ∷ 7 ∷ 0 ∷ 4 ∷ 4 ∷ 7 ∷ 6 ∷ 4 ∷ 4 ∷ 8 ∷ 1 ∷ []

two⁶⁴-value : Decimal.⟦ two⁶⁴ ⟧ ≡ 18446744073709551616
two⁶⁴-value = refl

-- Its square, 2^128, computed limb by limb.
two¹²⁸ : Decimal.normalise (Decimal.mul two⁶⁴ two⁶⁴) ≡ 6 ∷ 5 ∷ 4 ∷ 1 ∷ 1 ∷ 2 ∷ 8 ∷ 6 ∷ 7 ∷ 1 ∷ 3 ∷ 4 ∷ 7 ∷ 0 ∷ 6 ∷ 4 ∷ 7 ∷ 3 ∷ 3 ∷ 6 ∷ 4 ∷ 3 ∷ 6 ∷ 4 ∷ 8 ∷ 3 ∷ 9 ∷ 0 ∷ 2 ∷ 9 ∷ 6 ∷ 6 ∷ 3 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 4 ∷ 3 ∷ []
two¹²⁸ = refl

two¹²⁸-value : Decimal.⟦ Decimal.mul two⁶⁴ two⁶⁴ ⟧ ≡ 340282366920938463463374607431768211456
two¹²⁸-value = refl

-- 2^128 = 7 · 48611766702991209066196372490252601636 + 4.
quotient-by-7 : Decimal.normalise (fst (Decimal.divmod-limbs 6 (6 ∷ 5 ∷ 4 ∷ 1 ∷ 1 ∷ 2 ∷ 8 ∷ 6 ∷ 7 ∷ 1 ∷ 3 ∷ 4 ∷ 7 ∷ 0 ∷ 6 ∷ 4 ∷ 7 ∷ 3 ∷ 3 ∷ 6 ∷ 4 ∷ 3 ∷ 6 ∷ 4 ∷ 8 ∷ 3 ∷ 9 ∷ 0 ∷ 2 ∷ 9 ∷ 6 ∷ 6 ∷ 3 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 4 ∷ 3 ∷ [])))
                ≡ 6 ∷ 3 ∷ 6 ∷ 1 ∷ 0 ∷ 6 ∷ 2 ∷ 5 ∷ 2 ∷ 0 ∷ 9 ∷ 4 ∷ 2 ∷ 7 ∷ 3 ∷ 6 ∷ 9 ∷ 1 ∷ 6 ∷ 6 ∷ 0 ∷ 9 ∷ 0 ∷ 2 ∷ 1 ∷ 9 ∷ 9 ∷ 2 ∷ 0 ∷ 7 ∷ 6 ∷ 6 ∷ 7 ∷ 1 ∷ 1 ∷ 6 ∷ 8 ∷ 4 ∷ []
quotient-by-7 = refl

remainder-by-7 : snd (Decimal.divmod-limbs 6 (6 ∷ 5 ∷ 4 ∷ 1 ∷ 1 ∷ 2 ∷ 8 ∷ 6 ∷ 7 ∷ 1 ∷ 3 ∷ 4 ∷ 7 ∷ 0 ∷ 6 ∷ 4 ∷ 7 ∷ 3 ∷ 3 ∷ 6 ∷ 4 ∷ 3 ∷ 6 ∷ 4 ∷ 8 ∷ 3 ∷ 9 ∷ 0 ∷ 2 ∷ 9 ∷ 6 ∷ 6 ∷ 3 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 4 ∷ 3 ∷ [])) ≡ 4
remainder-by-7 = refl
