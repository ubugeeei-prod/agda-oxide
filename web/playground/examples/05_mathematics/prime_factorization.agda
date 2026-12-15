module prime_factorization where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Prime factorisation and the fundamental theorem of arithmetic.
--
-- Proved for every n ≥ 1:
-- * existence: factors-of n returns a list of primes whose product is
--   n, by repeatedly dividing out the least divisor ≥ 2, which is
--   proved prime;
-- * Euclid's lemma: a prime dividing a · b divides a or b, through the
--   Bézout coefficients that Euclid's algorithm returns;
-- * uniqueness: any two lists of primes with equal products are
--   permutations of each other, so all factorisations of n agree up to
--   order.
-- The factorisations of 360 and 143 are computed.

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

-- The remainder and quotient are unique.
divmod-unique : ∀ {D q q′ r r′} → r < D → r′ < D →
                r + q * D ≡ r′ + q′ * D → (r ≡ r′) × (q ≡ q′)
divmod-unique {D} {zero}  {zero}  {r} {r′} p p′ e =
  trans (sym (+-identityʳ r)) (trans (cong (r +_) (sym (*-zeroʳ 0))) (trans e (+-identityʳ r′)))
  , refl
divmod-unique {D} {zero}  {suc q′} {r} {r′} p p′ e =
  ⊥-elim (<-irrefl (≤-trans p (subst (D ≤_) (sym (trans (sym (+-identityʳ r)) e)) (big r′ q′))))
  where
    big : ∀ r q → D ≤ r + (D + q * D)
    big r q = ≤-trans (≤-+ʳ D (q * D)) (≤-+ˡ r (D + q * D))
divmod-unique {D} {suc q} {zero}  {r} {r′} p p′ e =
  ⊥-elim (<-irrefl (≤-trans p′ (subst (D ≤_) (trans e (+-identityʳ r′)) (big r q))))
  where
    big : ∀ r q → D ≤ r + (D + q * D)
    big r q = ≤-trans (≤-+ʳ D (q * D)) (≤-+ˡ r (D + q * D))
divmod-unique {D} {suc q} {suc q′} {r} {r′} p p′ e
  with divmod-unique {D} {q} {q′} p p′
         (+-cancelˡ D (trans (swap-middle D r (q * D)) (trans e (swap-middle r′ D (q′ * D)))))
... | r≡r′ , q≡q′ = r≡r′ , cong suc q≡q′

-- Divisibility is decidable.
_∣?_ : ∀ d n → Dec (d ∣ n)
zero  ∣? zero    = yes (0 , refl)
zero  ∣? suc n   = no λ { (q , e) → zero≢suc (trans (sym (*-zeroʳ q)) e) }
  where
    zero≢suc : ∀ {n} → ¬ (0 ≡ suc n)
    zero≢suc ()
suc d ∣? n with divide n d
... | divmod q zero    _ e = yes (q , sym e)
... | divmod q (suc r) b e = no λ { (k , e′) → suc≢zero (fst (divmod-unique {suc d} {q} {k} {suc r} {0} b (s≤s z≤n) (trans (sym e) (sym e′)))) }
  where
    suc≢zero : ∀ {n} → ¬ (suc n ≡ 0)
    suc≢zero ()

------------------------------------------------------------------------
-- Primes

-- A prime has exactly the divisors 1 and itself.
record Prime (p : Nat) : Set where
  field
    two≤p : 2 ≤ p
    only  : ∀ {d} → d ∣ p → (d ≡ 1) ⊎ (d ≡ p)

0∣→0 : ∀ {n} → 0 ∣ n → n ≡ 0
0∣→0 (q , e) = trans (sym e) (*-zeroʳ q)

-- The least divisor of m that is at least 2.
record LeastDivisor (m : Nat) : Set where
  constructor least
  field
    d       : Nat
    two≤d   : 2 ≤ d
    d∣m     : d ∣ m
    minimal : ∀ {e} → 2 ≤ e → e < d → ¬ e ∣ m

-- Trial division: try d, d + 1, … in turn; t counts the candidates
-- left before m itself, which always divides m.
search : ∀ m t d → d + t ≡ m → 2 ≤ d → (∀ {e} → 2 ≤ e → e < d → ¬ e ∣ m) → LeastDivisor m
search m t d eq two below with d ∣? m
... | yes d∣m = record { d = d ; two≤d = two ; d∣m = d∣m ; minimal = below }
search m zero    d eq two below | no ¬d∣m =
  ⊥-elim (¬d∣m (subst (d ∣_) (trans (sym (+-identityʳ d)) eq) ∣-refl))
search m (suc t) d eq two below | no ¬d∣m =
  search m t (suc d) (trans (sym (+-suc d t)) eq) (≤-step two) below′
  where
    below′ : ∀ {e} → 2 ≤ e → e < suc d → ¬ e ∣ m
    below′ two≤e e<sd with ≤→<⊎≡ (≤-pred e<sd)
    ... | inj₁ e<d  = below two≤e e<d
    ... | inj₂ refl = ¬d∣m

least-divisor : ∀ m → 2 ≤ m → LeastDivisor m
least-divisor zero          ()
least-divisor (suc zero)    (s≤s ())
least-divisor (suc (suc m)) _ = search (suc (suc m)) m 2 refl (s≤s (s≤s z≤n)) none
  where
    none : ∀ {e} → 2 ≤ e → e < 2 → ¬ e ∣ suc (suc m)
    none (s≤s (s≤s z≤n)) (s≤s (s≤s ()))

-- The least divisor is prime: a divisor e of it with 2 ≤ e < d would
-- divide m and contradict minimality.
least-prime : ∀ {m} (l : LeastDivisor m) → Prime (LeastDivisor.d l)
least-prime (least zero          () _ _)
least-prime (least (suc zero)    (s≤s ()) _ _)
least-prime {m} (least (suc (suc d)) two≤d d∣m minimal) = record { two≤p = two≤d ; only = only }
  where
    only : ∀ {e} → e ∣ suc (suc d) → (e ≡ 1) ⊎ (e ≡ suc (suc d))
    only {zero} e∣d with 0∣→0 e∣d
    ... | ()
    only {suc zero} e∣d = inj₁ refl
    only {suc (suc e)} e∣d with ≤→<⊎≡ (∣-≤ e∣d)
    ... | inj₁ e<d = ⊥-elim (minimal (s≤s (s≤s z≤n)) e<d (∣-trans e∣d d∣m))
    ... | inj₂ e≡d = inj₂ e≡d
*-mono₂ : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
*-mono₂ {a} {b} {c} {d} p q =
  ≤-trans (*-mono-≤ c p) (subst₂ _≤_ (*-comm c b) (*-comm d b) (*-mono-≤ b q))
  where
    subst₂ : ∀ {A B : Set} (R : A → B → Set) {x y u v} → x ≡ y → u ≡ v → R x u → R y v
    subst₂ R refl refl r = r

------------------------------------------------------------------------
-- Existence of prime factorisations

product : List Nat → Nat
product []       = 1
product (x ∷ xs) = x * product xs

data All (P : Nat → Set) : List Nat → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

-- A factorisation of n into primes.
record Factorisation (n : Nat) : Set where
  constructor factorisation
  field
    factors : List Nat
    primes  : All Prime factors
    equals  : product factors ≡ n

-- q < q · p when q ≥ 1 and p ≥ 2.
<-*-cofactor : ∀ q p → 1 ≤ q → 2 ≤ p → q < q * p
<-*-cofactor zero    p             () _
<-*-cofactor (suc q) zero          _  ()
<-*-cofactor (suc q) (suc zero)    _  (s≤s ())
<-*-cofactor (suc q) (suc (suc p)) _  _ =
  s≤s (s≤s (≤-trans (subst (q ≤_) (sym (*-suc q (suc p))) (≤-+ʳ q (q * suc p)))
                    (≤-+ˡ p (q * suc (suc p)))))

-- Divide out the least prime divisor and recurse on the cofactor. The
-- fuel k bounds n.
factorise : ∀ k n → n ≤ k → 1 ≤ n → Factorisation n
factorise k       (suc zero)    _ _ = factorisation [] [] refl
factorise zero    (suc (suc m)) () _
factorise (suc k) (suc (suc m)) (s≤s bound) _ =
  split (least-divisor (suc (suc m)) (s≤s (s≤s z≤n)))
  where
    n = suc (suc m)
    split : LeastDivisor n → Factorisation n
    split l@(least p two≤p (zero , ()) minimal)
    split l@(least p two≤p (suc q , e) minimal) with factorise k (suc q) (≤-trans (≤-pred (subst (suc q <_) e cofactor<n)) bound) (s≤s z≤n)
      where
        cofactor<n : suc q < suc q * p
        cofactor<n = <-*-cofactor (suc q) p (s≤s z≤n) two≤p
    ... | factorisation qs ps eq =
          factorisation (p ∷ qs) (least-prime l ∷ ps) (trans (cong (p *_) eq) (trans (*-comm p (suc q)) e))

factors-of : ∀ n → 1 ≤ n → Factorisation n
factors-of n one = factorise n n ≤-refl one

------------------------------------------------------------------------
-- Euclid's lemma

-- A prime dividing a product divides a factor. If p does not divide a,
-- then gcd(p, a) = 1, and multiplying Bézout's identity by b exhibits b
-- as a difference of two multiples of p.
euclid-lemma : ∀ {p} a b → Prime p → p ∣ a * b → (p ∣ a) ⊎ (p ∣ b)
euclid-lemma {p} a b P p∣ab with gcd p a
... | record { g = g ; g∣a = g∣p ; g∣b = g∣a ; bezout = bz } with Prime.only P g∣p
...   | inj₂ refl = inj₁ g∣a
...   | inj₁ refl = inj₂ (from bz)
  where
    p∣aby : ∀ y → p ∣ (a * y) * b
    p∣aby y = subst (p ∣_) (lemma y) (∣-*ˡ y p∣ab)
      where
        lemma : ∀ y → y * (a * b) ≡ (a * y) * b
        lemma y =
          y * (a * b) ≡⟨ sym (*-assoc y a b) ⟩
          (y * a) * b ≡⟨ cong (_* b) (*-comm y a) ⟩
          (a * y) * b ∎

    p∣pxb : ∀ x → p ∣ (p * x) * b
    p∣pxb x = subst (p ∣_) (sym (*-assoc p x b)) (∣-*ʳ (x * b) (∣-refl {p}))

    from : Bezout p a 1 → p ∣ b
    from (left x y e) =
      ∣-cancel (p∣aby y) (subst (p ∣_) (trans (cong (_* b) e) (trans (*-distribʳ (a * y) 1 b) (cong ((a * y) * b +_) (+-identityʳ b)))) (p∣pxb x))
    from (right x y e) =
      ∣-cancel (p∣pxb x) (subst (p ∣_) (trans (cong (_* b) e) (trans (*-distribʳ (p * x) 1 b) (cong ((p * x) * b +_) (+-identityʳ b)))) (p∣aby y))

------------------------------------------------------------------------
-- Uniqueness of prime factorisations

infix 4 _∈_ _↭_

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- ys is zs with one occurrence of x inserted.
data Remove (x : Nat) : List Nat → List Nat → Set where
  here  : ∀ {ys} → Remove x (x ∷ ys) ys
  there : ∀ {y ys zs} → Remove x ys zs → Remove x (y ∷ ys) (y ∷ zs)

-- Two lists are permutations of each other.
data _↭_ : List Nat → List Nat → Set where
  []  : [] ↭ []
  _∷_ : ∀ {x xs ys zs} → Remove x ys zs → xs ↭ zs → (x ∷ xs) ↭ ys

two≤prime-product : ∀ {q qs} → All Prime (q ∷ qs) → 2 ≤ product (q ∷ qs)
two≤prime-product {q} {qs} (P ∷ Ps) = subst (2 ≤_) (cong (q *_) refl) (lemma (Prime.two≤p P) (positive Ps))
  where
    positive : ∀ {xs} → All Prime xs → 1 ≤ product xs
    positive []       = s≤s z≤n
    positive (P ∷ Ps) = *-mono₂ (≤-trans (s≤s z≤n) (Prime.two≤p P)) (positive Ps)
    lemma : 2 ≤ q → 1 ≤ product qs → 2 ≤ q * product qs
    lemma p r = *-mono₂ {2} {q} {1} p r

prime≢1 : ∀ {p} → Prime p → ¬ (p ≡ 1)
prime≢1 P refl with Prime.two≤p P
... | s≤s ()

-- A prime dividing a product of primes is one of them.
prime-∣-product : ∀ {p} qs → Prime p → All Prime qs → p ∣ product qs → p ∈ qs
prime-∣-product []       P []       p∣1 = ⊥-elim (prime≢1 P (∣1 p∣1))
prime-∣-product (q ∷ qs) P (Q ∷ Qs) p∣ with euclid-lemma q (product qs) P p∣
... | inj₂ p∣qs = there (prime-∣-product qs P Qs p∣qs)
... | inj₁ p∣q with Prime.only Q p∣q
...   | inj₁ p≡1 = ⊥-elim (prime≢1 P p≡1)
...   | inj₂ refl = here

∈→Remove : ∀ {x ys} → x ∈ ys → Σ (List Nat) (Remove x ys)
∈→Remove here      = _ , here
∈→Remove (there e) with ∈→Remove e
... | zs , r = _ , there r

product-remove : ∀ {x ys zs} → Remove x ys zs → product ys ≡ x * product zs
product-remove here = refl
product-remove {x} (there {y} {ys} {zs} r) =
  y * product ys       ≡⟨ cong (y *_) (product-remove r) ⟩
  y * (x * product zs) ≡⟨ sym (*-assoc y x (product zs)) ⟩
  (y * x) * product zs ≡⟨ cong (_* product zs) (*-comm y x) ⟩
  (x * y) * product zs ≡⟨ *-assoc x y (product zs) ⟩
  x * (y * product zs) ∎

all-remove : ∀ {P x ys zs} → Remove x ys zs → All P ys → All P zs
all-remove here      (p ∷ ps) = ps
all-remove (there r) (p ∷ ps) = p ∷ all-remove r ps

*-cancelˡ : ∀ {a b} c → suc c * a ≡ suc c * b → a ≡ b
*-cancelˡ {a} {b} c e = *-cancelʳ c (trans (*-comm a (suc c)) (trans e (*-comm (suc c) b)))

-- The fundamental theorem of arithmetic, uniqueness half: two lists of
-- primes with the same product are permutations of each other.
unique : ∀ ps qs → All Prime ps → All Prime qs → product ps ≡ product qs → ps ↭ qs
unique []       []       _  _  _ = []
unique []       (q ∷ qs) _  Qs e with two≤prime-product Qs
... | two≤ = ⊥-elim (<-irrefl (subst (2 ≤_) (sym e) two≤))
unique (p ∷ ps) qs (P ∷ Ps) Qs e with ∈→Remove (prime-∣-product qs P Qs (subst (p ∣_) e (∣-*ʳ (product ps) (∣-refl {p}))))
... | zs , r = r ∷ unique ps zs Ps (all-remove r Qs) (cancel (Prime.two≤p P))
  where
    cancel : 2 ≤ p → product ps ≡ product zs
    cancel (s≤s {n = c} _) = *-cancelˡ c (trans e (product-remove r))

-- All factorisations of n agree up to order.
factorisations-agree : ∀ {n} (f g : Factorisation n) →
                       Factorisation.factors f ↭ Factorisation.factors g
factorisations-agree (factorisation fs Fs ef) (factorisation gs Gs eg) =
  unique fs gs Fs Gs (trans ef (sym eg))

------------------------------------------------------------------------
-- Computed examples

factors-360 : Factorisation.factors (factors-of 360 (s≤s z≤n)) ≡ 2 ∷ 2 ∷ 2 ∷ 3 ∷ 3 ∷ 5 ∷ []
factors-360 = refl

factors-143 : Factorisation.factors (factors-of 143 (s≤s z≤n)) ≡ 11 ∷ 13 ∷ []
factors-143 = refl
