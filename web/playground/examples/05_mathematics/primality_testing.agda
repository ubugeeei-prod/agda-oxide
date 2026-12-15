module primality_testing where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Primality testing by trial division, proved correct both ways.
--
-- Proved for every n:
-- * prime? decides primality: it returns a proof that n is prime or a
--   proof that it is not, by finding the least divisor d ≥ 2 and
--   comparing it with n;
-- * the Boolean test is-prime, which stops trial division as soon as
--   d · d > n, returns true exactly for the primes: is-prime-sound and
--   is-prime-complete. Its soundness rests on sqrt-bound, which says
--   that a number with no divisor in [2, d) and below d · d is prime.
-- Division with remainder, the uniqueness of quotient and remainder,
-- and the decidability of divisibility are proved along the way. The
-- answers for particular numbers are computed.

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
------------------------------------------------------------------------
-- Primality by trial division

-- Primality is decidable: n ≥ 2 is prime exactly when its least
-- divisor ≥ 2 is n itself.
prime? : ∀ n → Dec (Prime n)
prime? zero          = no λ P → ¬2≤0 (Prime.two≤p P)
  where
    ¬2≤0 : ¬ (2 ≤ 0)
    ¬2≤0 ()
prime? (suc zero)    = no λ P → ¬2≤1 (Prime.two≤p P)
  where
    ¬2≤1 : ¬ (2 ≤ 1)
    ¬2≤1 (s≤s ())
prime? (suc (suc k)) = decide (least-divisor (suc (suc k)) (s≤s (s≤s z≤n)))
  where
    n = suc (suc k)
    decide : LeastDivisor n → Dec (Prime n)
    decide l@(least d two≤d d∣n minimal) with ≤→<⊎≡ (∣-≤ d∣n)
    ... | inj₂ d≡n = yes (subst Prime d≡n (least-prime l))
    ... | inj₁ d<n = no λ P → refute (Prime.only P d∣n)
      where
        refute : (d ≡ 1) ⊎ (d ≡ n) → ⊥
        refute (inj₁ refl) = ¬2≤1 two≤d
          where
            ¬2≤1 : ¬ (2 ≤ 1)
            ¬2≤1 (s≤s ())
        refute (inj₂ refl) = <-irrefl d<n

-- The fast test stops at √n: it tries d = 2, 3, … while d · d ≤ n.
-- The fuel f keeps d + f = n + 1, so it never runs out early.
trial : (n d f : Nat) → Bool
trial n d zero    = true
trial n d (suc f) with ≤-or-> (d * d) n
... | inj₂ _ = true
... | inj₁ _ with d ∣? n
...   | yes _ = false
...   | no _  = trial n (suc d) f

is-prime : Nat → Bool
is-prime zero          = false
is-prime (suc zero)    = false
is-prime (suc (suc k)) = trial (suc (suc k)) 2 (suc k)

*-mono₂ : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
*-mono₂ {a} {b} {c} {d} p q =
  ≤-trans (*-mono-≤ c p) (subst₂ _≤_ (*-comm c b) (*-comm d b) (*-mono-≤ b q))
  where
    subst₂ : ∀ {A B : Set} (R : A → B → Set) {x y u v} → x ≡ y → u ≡ v → R x u → R y v
    subst₂ R refl refl r = r

+suc≰ : ∀ n m → ¬ (n + suc m ≤ n)
+suc≰ zero    m ()
+suc≰ (suc n) m (s≤s p) = +suc≰ n m p

-- If no e with 2 ≤ e < d divides n and n < d · d, then n is prime.
-- Otherwise the least divisor d₀ < n would have a cofactor q ≥ d₀, and
-- d · d ≤ d₀ · d₀ ≤ q · d₀ = n.
sqrt-bound : ∀ {n d} → 2 ≤ n → (∀ {e} → 2 ≤ e → e < d → ¬ e ∣ n) → n < d * d → Prime n
sqrt-bound {zero} () _ _
sqrt-bound {suc m} {d} two≤n below n<dd = from (least-divisor n two≤n)
  where
    n = suc m
    from : LeastDivisor n → Prime n
    from l@(least d₀ two≤d₀ (q , q*d₀≡n) minimal) with ≤→<⊎≡ (∣-≤ (q , q*d₀≡n))
    ... | inj₂ d₀≡n = subst Prime d₀≡n (least-prime l)
    ... | inj₁ d₀<n = ⊥-elim (<-irrefl (≤-trans n<dd (subst (d * d ≤_) q*d₀≡n (*-mono₂ d≤q d≤d₀))))
      where
        d≤d₀ : d ≤ d₀
        d≤d₀ with ≤-or-> d d₀
        ... | inj₁ p   = p
        ... | inj₂ d₀<d = ⊥-elim (below two≤d₀ d₀<d (q , q*d₀≡n))

        q∣n : q ∣ n
        q∣n = d₀ , trans (*-comm d₀ q) q*d₀≡n

        cofactor : ∀ q → q * d₀ ≡ n → 2 ≤ q
        cofactor zero          ()
        cofactor (suc zero)    e = ⊥-elim (<-irrefl (subst (_< n) (trans (sym (+-identityʳ d₀)) e) d₀<n))
        cofactor (suc (suc _)) _ = s≤s (s≤s z≤n)

        two≤q : 2 ≤ q
        two≤q = cofactor q q*d₀≡n

        d≤q : d ≤ q
        d≤q with ≤-or-> d₀ q
        ... | inj₁ p    = ≤-trans d≤d₀ p
        ... | inj₂ q<d₀ = ⊥-elim (minimal two≤q q<d₀ q∣n)

<-square : ∀ {n d} → n < d → n < d * d
<-square {n} {suc d} p = ≤-trans p (≤-+ʳ (suc d) (d * suc d))

-- Soundness: a true answer means n is prime.
trial-sound : ∀ n d f → d + f ≡ suc n → 2 ≤ n →
              (∀ {e} → 2 ≤ e → e < d → ¬ e ∣ n) → trial n d f ≡ true → Prime n
trial-sound n d zero    e two≤n below _ =
  sqrt-bound two≤n below (<-square (subst (n <_) (sym (trans (sym (+-identityʳ d)) e)) ≤-refl))
trial-sound n d (suc f) e two≤n below t with ≤-or-> (d * d) n
... | inj₂ n<dd = sqrt-bound two≤n below n<dd
... | inj₁ _ with d ∣? n
...   | no ¬d∣n = trial-sound n (suc d) f (trans (sym (+-suc d f)) e) two≤n below′ t
  where
    below′ : ∀ {e} → 2 ≤ e → e < suc d → ¬ e ∣ n
    below′ two≤e e<sd with ≤→<⊎≡ (≤-pred e<sd)
    ... | inj₁ e<d  = below two≤e e<d
    ... | inj₂ refl = ¬d∣n

-- Completeness: on a prime, every candidate d ≥ 2 with d · d ≤ n fails
-- to divide n, since its only divisors are 1 and n, and n · n > n.
trial-complete : ∀ n d f → 2 ≤ d → Prime n → trial n d f ≡ true
trial-complete n d zero    two≤d P = refl
trial-complete n d (suc f) two≤d P with ≤-or-> (d * d) n
... | inj₂ _ = refl
... | inj₁ dd≤n with d ∣? n
...   | no _    = trial-complete n (suc d) f (≤-step two≤d) P
...   | yes d∣n with Prime.only P d∣n
...     | inj₁ refl with two≤d
...       | s≤s ()
trial-complete n d (suc f) (s≤s (s≤s {n = k} _)) P | inj₁ dd≤n | yes d∣n | inj₂ refl =
  ⊥-elim (+suc≰ d (suc (k + k * d)) dd≤n)

is-prime-sound : ∀ n → is-prime n ≡ true → Prime n
is-prime-sound zero          ()
is-prime-sound (suc zero)    ()
is-prime-sound (suc (suc k)) t =
  trial-sound (suc (suc k)) 2 (suc k) refl (s≤s (s≤s z≤n)) none t
  where
    none : ∀ {e} → 2 ≤ e → e < 2 → ¬ e ∣ suc (suc k)
    none (s≤s (s≤s z≤n)) (s≤s (s≤s ()))

is-prime-complete : ∀ n → Prime n → is-prime n ≡ true
is-prime-complete zero          P with Prime.two≤p P
... | ()
is-prime-complete (suc zero)    P with Prime.two≤p P
... | s≤s ()
is-prime-complete (suc (suc k)) P = trial-complete (suc (suc k)) 2 (suc k) (s≤s (s≤s z≤n)) P

------------------------------------------------------------------------
-- Computed examples

is-prime-97 : is-prime 97 ≡ true
is-prime-97 = refl

-- 91 = 7 · 13.
is-prime-91 : is-prime 91 ≡ false
is-prime-91 = refl

is-prime-997 : is-prime 997 ≡ true
is-prime-997 = refl

filter : ∀ {A : Set} → (A → Bool) → List A → List A
filter p []       = []
filter p (x ∷ xs) with p x
... | true  = x ∷ filter p xs
... | false = filter p xs

range : Nat → List Nat
range zero    = []
range (suc n) = range-from 0 (suc n)
  where
    range-from : Nat → Nat → List Nat
    range-from k zero    = []
    range-from k (suc m) = k ∷ range-from (suc k) m

primes-below-30 : filter is-prime (range 30) ≡ 2 ∷ 3 ∷ 5 ∷ 7 ∷ 11 ∷ 13 ∷ 17 ∷ 19 ∷ 23 ∷ 29 ∷ []
primes-below-30 = refl

-- The decision procedure produces the proof itself.
thirteen : Prime 13
thirteen with prime? 13
... | yes p = p
... | no ¬p = ⊥-elim (¬p (is-prime-sound 13 refl))
