module fermat_little_theorem where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Fermat's little theorem, a^p ≡ a (mod p), for the primes up to 13.
--
-- Proved for all naturals a: a power's remainder modulo m depends only
-- on the base's remainder (mod-^), and modular exponentiation computes
-- that remainder (pow-mod-correct). So if r^m ≡ r (mod m) holds for the
-- m residues r < m, it holds for every a (fermat). The finite check
-- over the residues is decided by computation for m = 2, 3, 5, 7, 11
-- and 13, which gives the theorem for those primes and all a.
--
-- Not proved: the theorem for every prime. The general proof needs the
-- binomial theorem or a counting argument and is not attempted here.
-- The check is not a primality test either: it fails for 4, but it
-- passes for Carmichael numbers such as 561.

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
-- Arithmetic modulo m

-- The remainder of n divided by suc d.
_mod_ : Nat → Nat → Nat
n mod zero  = n
n mod suc d = DivMod.remainder (divide n d)

infixl 7 _mod_

mod-< : ∀ n d → n mod suc d < suc d
mod-< n d = DivMod.bounded (divide n d)

mod-equation : ∀ n d → n ≡ n mod suc d + DivMod.quotient (divide n d) * suc d
mod-equation n d = DivMod.equation (divide n d)

-- Any representation n = r + q · m with r < m gives the remainder.
mod-unique : ∀ {n d r} q → r < suc d → n ≡ r + q * suc d → n mod suc d ≡ r
mod-unique {n} {d} q r<m e =
  fst (divmod-unique {suc d} {DivMod.quotient (divide n d)} {q} {n mod suc d} {_}
         (mod-< n d) r<m (trans (sym (mod-equation n d)) e))

mod-of-small : ∀ {r d} → r < suc d → r mod suc d ≡ r
mod-of-small {r} r<m = mod-unique 0 r<m (sym (+-identityʳ r))

-- Adding a multiple of m does not change the remainder.
mod-+-multiple : ∀ a k d → (a + k * suc d) mod suc d ≡ a mod suc d
mod-+-multiple a k d = mod-unique (q + k) (mod-< a d) (
  a + k * suc d                         ≡⟨ cong (_+ k * suc d) (mod-equation a d) ⟩
  (a mod suc d + q * suc d) + k * suc d ≡⟨ +-assoc (a mod suc d) (q * suc d) (k * suc d) ⟩
  a mod suc d + (q * suc d + k * suc d) ≡⟨ cong (a mod suc d +_) (sym (*-distribʳ q k (suc d))) ⟩
  a mod suc d + (q + k) * suc d ∎)
  where q = DivMod.quotient (divide a d)

-- A product's remainder depends only on the factors' remainders.
mod-*ˡ : ∀ a b d → (a * b) mod suc d ≡ (a mod suc d * b) mod suc d
mod-*ˡ a b d = trans (cong (_mod suc d) split) (mod-+-multiple (a mod suc d * b) (q * b) d)
  where
    q = DivMod.quotient (divide a d)
    split : a * b ≡ a mod suc d * b + (q * b) * suc d
    split =
      a * b                               ≡⟨ cong (_* b) (mod-equation a d) ⟩
      (a mod suc d + q * suc d) * b       ≡⟨ *-distribʳ (a mod suc d) (q * suc d) b ⟩
      a mod suc d * b + (q * suc d) * b   ≡⟨ cong (a mod suc d * b +_) (lemma q (suc d) b) ⟩
      a mod suc d * b + (q * b) * suc d ∎
      where
        lemma : ∀ x y z → (x * y) * z ≡ (x * z) * y
        lemma x y z =
          (x * y) * z ≡⟨ *-assoc x y z ⟩
          x * (y * z) ≡⟨ cong (x *_) (*-comm y z) ⟩
          x * (z * y) ≡⟨ sym (*-assoc x z y) ⟩
          (x * z) * y ∎

mod-*ʳ : ∀ a b d → (a * b) mod suc d ≡ (a * (b mod suc d)) mod suc d
mod-*ʳ a b d =
  (a * b) mod suc d             ≡⟨ cong (_mod suc d) (*-comm a b) ⟩
  (b * a) mod suc d             ≡⟨ mod-*ˡ b a d ⟩
  (b mod suc d * a) mod suc d   ≡⟨ cong (_mod suc d) (*-comm (b mod suc d) a) ⟩
  (a * (b mod suc d)) mod suc d ∎

_^_ : Nat → Nat → Nat
a ^ zero  = 1
a ^ suc n = a * a ^ n

infixr 8 _^_

-- A power's remainder depends only on the base's remainder.
mod-^ : ∀ a n d → (a ^ n) mod suc d ≡ ((a mod suc d) ^ n) mod suc d
mod-^ a zero    d = refl
mod-^ a (suc n) d =
  (a * a ^ n) mod suc d                                 ≡⟨ mod-*ˡ a (a ^ n) d ⟩
  (r * a ^ n) mod suc d                                 ≡⟨ mod-*ʳ r (a ^ n) d ⟩
  (r * ((a ^ n) mod suc d)) mod suc d                   ≡⟨ cong (λ x → (r * x) mod suc d) (mod-^ a n d) ⟩
  (r * ((r ^ n) mod suc d)) mod suc d                   ≡⟨ sym (mod-*ʳ r (r ^ n) d) ⟩
  (r * r ^ n) mod suc d ∎
  where r = a mod suc d

-- Modular exponentiation keeps every intermediate value below m², so it
-- computes the same remainder cheaply.
pow-mod : Nat → Nat → Nat → Nat
pow-mod a zero    d = 1 mod suc d
pow-mod a (suc n) d = (a * pow-mod a n d) mod suc d

pow-mod-correct : ∀ a n d → pow-mod a n d ≡ (a ^ n) mod suc d
pow-mod-correct a zero    d = refl
pow-mod-correct a (suc n) d =
  trans (cong (λ x → (a * x) mod suc d) (pow-mod-correct a n d)) (sym (mod-*ʳ a (a ^ n) d))

------------------------------------------------------------------------
-- Fermat's little theorem, decided prime by prime

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

-- Does r^m ≡ r (mod m) hold for every residue r < m? A finite check
-- of the residues below k, for m = suc d.
residues-check : Nat → Nat → Bool
residues-check d zero    = true
residues-check d (suc r) with pow-mod r (suc d) d == r
... | true  = residues-check d r
... | false = false

fermat-check : Nat → Bool
fermat-check zero    = true
fermat-check (suc d) = residues-check d (suc d)

fermat-check-sound : ∀ d → fermat-check (suc d) ≡ true → ∀ r → r < suc d → pow-mod r (suc d) d ≡ r
fermat-check-sound d c = go-sound (suc d) c
  where
    go : Nat → Bool
    go = residues-check d

    go-sound : ∀ k → go k ≡ true → ∀ r → r < k → pow-mod r (suc d) d ≡ r
    go-sound zero    _ r ()
    go-sound (suc k) g r r<k with pow-mod k (suc d) d == k in eq
    go-sound (suc k) g r r<k | true with ≤→<⊎≡ (≤-pred r<k)
    ... | inj₁ r<k′ = go-sound k g r r<k′
    ... | inj₂ refl = ==-sound _ _ eq
    go-sound (suc k) () r r<k | false

-- If the finite check passes for m, then a^m ≡ a (mod m) for every a:
-- reduce a to its remainder, which the check covers.
fermat : ∀ d → fermat-check (suc d) ≡ true → ∀ a → (a ^ suc d) mod suc d ≡ a mod suc d
fermat d c a =
  (a ^ suc d) mod suc d          ≡⟨ mod-^ a (suc d) d ⟩
  (r ^ suc d) mod suc d          ≡⟨ sym (pow-mod-correct r (suc d) d) ⟩
  pow-mod r (suc d) d            ≡⟨ fermat-check-sound d c r (mod-< a d) ⟩
  r ∎
  where r = a mod suc d

------------------------------------------------------------------------
-- The primes up to 13

fermat-2 : ∀ a → (a ^ 2) mod 2 ≡ a mod 2
fermat-2 = fermat 1 refl

fermat-3 : ∀ a → (a ^ 3) mod 3 ≡ a mod 3
fermat-3 = fermat 2 refl

fermat-5 : ∀ a → (a ^ 5) mod 5 ≡ a mod 5
fermat-5 = fermat 4 refl

fermat-7 : ∀ a → (a ^ 7) mod 7 ≡ a mod 7
fermat-7 = fermat 6 refl

fermat-11 : ∀ a → (a ^ 11) mod 11 ≡ a mod 11
fermat-11 = fermat 10 refl

fermat-13 : ∀ a → (a ^ 13) mod 13 ≡ a mod 13
fermat-13 = fermat 12 refl

-- The composite 4 fails the check: 2^4 = 16 ≡ 0 (mod 4).
four-fails : fermat-check 4 ≡ false
four-fails = refl
