module gcd_bezout where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Euclid's algorithm and Bézout's identity over the naturals.
--
-- Proved for all inputs: the subtractive Euclidean algorithm returns a
-- common divisor g of a and b that every common divisor divides, so it
-- is the greatest; any two such g are equal; and the algorithm returns
-- Bézout coefficients x and y with a·x = b·y + g or b·y = a·x + g (the
-- naturals have no negative coefficients, so the side varies). The
-- converse also holds: a common divisor that is such a combination is
-- the greatest common divisor. The values for 84 and 36, and for 35
-- and 64, are computed.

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
-- Euclid's algorithm with Bézout coefficients

-- Bézout's identity without negative numbers: one of the two sides is
-- the other plus g.
data Bezout (a b g : Nat) : Set where
  left  : ∀ x y → a * x ≡ b * y + g → Bezout a b g
  right : ∀ x y → b * y ≡ a * x + g → Bezout a b g

-- A greatest common divisor of a and b, with its certificate.
record GCD (a b : Nat) : Set where
  field
    g        : Nat
    g∣a      : g ∣ a
    g∣b      : g ∣ b
    greatest : ∀ {d} → d ∣ a → d ∣ b → d ∣ g
    bezout   : Bezout a b g

swap-middle : ∀ p q r → p + (q + r) ≡ q + (p + r)
swap-middle p q r =
  p + (q + r) ≡⟨ sym (+-assoc p q r) ⟩
  (p + q) + r ≡⟨ cong (_+ r) (+-comm p q) ⟩
  (q + p) + r ≡⟨ +-assoc q p r ⟩
  q + (p + r) ∎

-- gcd(a, a + c) = gcd(a, c): the subtraction step of Euclid's
-- algorithm, with the coefficients updated.
step-less : ∀ {a b c} → b ≡ a + c → GCD a c → GCD a b
step-less {a} {b} {c} refl r = record
  { g = g ; g∣a = g∣a ; g∣b = ∣-+ g∣a g∣b
  ; greatest = λ d∣a d∣b → greatest d∣a (∣-cancel d∣a d∣b)
  ; bezout = coefficients bezout }
  where
    open GCD r using (g; g∣a; g∣b; greatest; bezout)
    coefficients : Bezout a c g → Bezout a (a + c) g
    coefficients (left x y e) = left (x + y) y (
      a * (x + y)           ≡⟨ *-distribˡ a x y ⟩
      a * x + a * y         ≡⟨ cong (_+ a * y) e ⟩
      (c * y + g) + a * y   ≡⟨ +-comm (c * y + g) (a * y) ⟩
      a * y + (c * y + g)   ≡⟨ sym (+-assoc (a * y) (c * y) g) ⟩
      (a * y + c * y) + g   ≡⟨ cong (_+ g) (sym (*-distribʳ a c y)) ⟩
      (a + c) * y + g ∎)
    coefficients (right x y e) = right (x + y) y (
      (a + c) * y           ≡⟨ *-distribʳ a c y ⟩
      a * y + c * y         ≡⟨ cong (a * y +_) e ⟩
      a * y + (a * x + g)   ≡⟨ swap-middle (a * y) (a * x) g ⟩
      a * x + (a * y + g)   ≡⟨ sym (+-assoc (a * x) (a * y) g) ⟩
      (a * x + a * y) + g   ≡⟨ cong (_+ g) (sym (*-distribˡ a x y)) ⟩
      a * (x + y) + g ∎)

-- gcd(b + c, b) = gcd(c, b).
step-greater : ∀ {a b c} → a ≡ b + c → GCD c b → GCD a b
step-greater {a} {b} {c} refl r = record
  { g = g ; g∣a = ∣-+ g∣b g∣a ; g∣b = g∣b
  ; greatest = λ d∣a d∣b → greatest (∣-cancel d∣b d∣a) d∣b
  ; bezout = coefficients bezout }
  where
    open GCD r using (g; g∣a; g∣b; greatest; bezout)
    coefficients : Bezout c b g → Bezout (b + c) b g
    coefficients (left x y e) = left x (x + y) (
      (b + c) * x           ≡⟨ *-distribʳ b c x ⟩
      b * x + c * x         ≡⟨ cong (b * x +_) e ⟩
      b * x + (b * y + g)   ≡⟨ sym (+-assoc (b * x) (b * y) g) ⟩
      (b * x + b * y) + g   ≡⟨ cong (_+ g) (sym (*-distribˡ b x y)) ⟩
      b * (x + y) + g ∎)
    coefficients (right x y e) = right x (x + y) (
      b * (x + y)           ≡⟨ *-distribˡ b x y ⟩
      b * x + b * y         ≡⟨ cong (b * x +_) e ⟩
      b * x + (c * x + g)   ≡⟨ sym (+-assoc (b * x) (c * x) g) ⟩
      (b * x + c * x) + g   ≡⟨ cong (_+ g) (sym (*-distribʳ b c x)) ⟩
      (b + c) * x + g ∎)

-- Subtractive Euclid. The fuel k bounds a + b and decreases with every
-- subtraction, so the recursion is structural.
euclid : ∀ k a b → a + b ≤ k → GCD a b
euclid k zero b _ = record
  { g = b ; g∣a = ∣0 b ; g∣b = ∣-refl ; greatest = λ _ d∣b → d∣b
  ; bezout = right 0 1 (*-identityʳ b) }
euclid k (suc a) zero _ = record
  { g = suc a ; g∣a = ∣-refl ; g∣b = ∣0 (suc a) ; greatest = λ d∣a _ → d∣a
  ; bezout = left 1 0 (*-identityʳ (suc a)) }
euclid zero    (suc a) (suc b) ()
euclid (suc k) (suc a) (suc b) (s≤s bound) with compare a b
... | less c e = step-less (cong suc e)
      (euclid k (suc a) (suc c) (lemma (subst (λ b → a + suc b ≤ k) e bound)))
  where
    lemma : a + suc (a + suc c) ≤ k → suc a + suc c ≤ k
    lemma p = ≤-trans (≤-+ˡ a (suc (a + suc c))) p
... | equal refl = record
  { g = suc a ; g∣a = ∣-refl ; g∣b = ∣-refl ; greatest = λ d∣a _ → d∣a
  ; bezout = left 1 0 (trans (*-identityʳ (suc a)) (cong (_+ suc a) (sym (*-zeroʳ a)))) }
... | greater c e = step-greater (cong suc e)
      (euclid k (suc c) (suc b) (lemma (subst (λ a → a + suc b ≤ k) e bound)))
  where
    lemma : (b + suc c) + suc b ≤ k → suc c + suc b ≤ k
    lemma p = ≤-trans (≤-+ˡ b (suc c + suc b)) (subst (_≤ k) (+-assoc b (suc c) (suc b)) p)

gcd : ∀ a b → GCD a b
gcd a b = euclid (a + b) a b ≤-refl

-- Mutual divisibility is equality, so all greatest common divisors of
-- a and b are equal.
∣-antisym : ∀ {a b} → a ∣ b → b ∣ a → a ≡ b
∣-antisym {zero}  {b} (p , e) _ = trans (sym (*-zeroʳ p)) e
∣-antisym {suc a} {zero}  _ (q , e) = ⊥-elim (zero≢suc (trans (sym (*-zeroʳ q)) e))
  where
    zero≢suc : ∀ {n} → ¬ (0 ≡ suc n)
    zero≢suc ()
∣-antisym {suc a} {suc b} p q = ≤-antisym (∣-≤ p) (∣-≤ q)

gcd-unique : ∀ {a b} (r s : GCD a b) → GCD.g r ≡ GCD.g s
gcd-unique r s = ∣-antisym (GCD.greatest s (GCD.g∣a r) (GCD.g∣b r))
                           (GCD.greatest r (GCD.g∣a s) (GCD.g∣b s))

-- A common divisor that is a Bézout combination is greatest: every
-- common divisor of a and b divides both sides of the identity.
bezout-greatest : ∀ {a b g d} → Bezout a b g → d ∣ a → d ∣ b → d ∣ g
bezout-greatest {a} {b} {d = d} (left x y e) d∣a d∣b =
  ∣-cancel (∣-*ʳ y d∣b) (subst (d ∣_) e (∣-*ʳ x d∣a))
bezout-greatest {a} {b} {d = d} (right x y e) d∣a d∣b =
  ∣-cancel (∣-*ʳ x d∣a) (subst (d ∣_) e (∣-*ʳ y d∣b))

------------------------------------------------------------------------
-- Computed examples

data Side : Set where
  a-side b-side : Side

-- Which side carries g, and the two coefficients.
coefficients : ∀ {a b g} → Bezout a b g → Σ Side (λ _ → Σ Nat (λ _ → Nat))
coefficients (left x y _)  = a-side , x , y
coefficients (right x y _) = b-side , x , y

-- Each result is computed once, with its gcd and its coefficients.
result : ∀ {a b} → GCD a b → Σ Nat (λ _ → Σ Side (λ _ → Σ Nat (λ _ → Nat)))
result r = GCD.g r , coefficients (GCD.bezout r)

-- gcd(84, 36) = 12 and 84 · 1 = 36 · 2 + 12.
gcd-84-36 : result (gcd 84 36) ≡ (12 , a-side , 1 , 2)
gcd-84-36 = refl

-- 35 and 64 are coprime, and 35 · 11 = 64 · 6 + 1, so 11 is the
-- inverse of 35 modulo 64.
gcd-35-64 : result (gcd 35 64) ≡ (1 , a-side , 11 , 6)
gcd-35-64 = refl
