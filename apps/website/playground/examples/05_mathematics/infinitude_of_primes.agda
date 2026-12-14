module infinitude_of_primes where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Euclid's theorem: there are infinitely many primes.
--
-- Proved for every n: some prime p satisfies n < p, and therefore no
-- prime is the largest. The proof is constructive: p is the least
-- divisor at least 2 of n! + 1, found by trial division, and the
-- development proves that this divisor is prime and exceeds n. Along
-- the way it proves division with remainder, the uniqueness of
-- quotient and remainder, and the decidability of divisibility. The
-- primes found above 4 and 5 are computed.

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
-- Euclid's theorem

_! : Nat → Nat
zero  ! = 1
suc n ! = suc n * n !

infix 10 _!

fact-pos : ∀ n → 1 ≤ n !
fact-pos zero    = s≤s z≤n
fact-pos (suc n) = ≤-trans (fact-pos n) (≤-+ʳ (n !) (n * n !))

-- Every d with 1 ≤ d ≤ n divides n!.
divides-fact : ∀ {d} n → 1 ≤ d → d ≤ n → d ∣ n !
divides-fact {zero}  n       () _
divides-fact {suc d} zero    _  ()
divides-fact {suc d} (suc n) one d≤sn with ≤→<⊎≡ d≤sn
... | inj₁ d<sn = ∣-*ˡ (suc n) (divides-fact n one (≤-pred d<sn))
... | inj₂ refl = ∣-*ʳ (n !) ∣-refl

-- For every n there is a prime above n: the least divisor p ≥ 2 of
-- n! + 1 is prime, and p ≤ n would make p divide both n! and n! + 1,
-- hence 1.
primes-unbounded : ∀ n → Σ Nat (λ p → Prime p × (n < p))
primes-unbounded n = p , least-prime l , above
  where
    two≤m : 2 ≤ n ! + 1
    two≤m = +-mono-≤ (fact-pos n) (≤-refl {1})

    l : LeastDivisor (n ! + 1)
    l = least-divisor (n ! + 1) two≤m

    p : Nat
    p = LeastDivisor.d l

    two≤p : 2 ≤ p
    two≤p = LeastDivisor.two≤d l

    above : n < p
    above with ≤-or-> p n
    ... | inj₂ n<p = n<p
    ... | inj₁ p≤n with ∣1 (∣-cancel (divides-fact n (≤-trans (s≤s z≤n) two≤p) p≤n) (LeastDivisor.d∣m l))
    ...   | p≡1 = ⊥-elim (<-irrefl (subst (λ q → 2 ≤ q) p≡1 two≤p))

-- So no prime is the largest.
no-largest-prime : ∀ p → Prime p → (∀ q → Prime q → q ≤ p) → ⊥
no-largest-prime p _ largest with primes-unbounded p
... | q , prime-q , p<q = <-irrefl (≤-trans p<q (largest q prime-q))

-- The prime found above 4 is 5, the least divisor of 4! + 1 = 25, and
-- the one above 5 is 11, the least divisor of 5! + 1 = 121.
above-4 : fst (primes-unbounded 4) ≡ 5
above-4 = refl

above-5 : fst (primes-unbounded 5) ≡ 11
above-5 = refl
