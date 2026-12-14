module analysis where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Sequences of natural numbers, studied in three parts:
--   1. limits in the ε–N style, and what they mean over the naturals;
--   2. bounded monotone sequences, which pause in every long enough window;
--   3. discrete calculus: sums, differences, and summation by parts.
-- Over the naturals a tolerance of ε = 0 is available, so a convergent
-- sequence is eventually constant. Part 1 proves this and uses it; the
-- reals are not modelled here.

------------------------------------------------------------------------
-- Equality, order, and arithmetic

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

record _×_ (A B : Set) : Set where
  constructor _,ˣ_
  field
    first  : A
    second : B

infix 4 _≤_ _<_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ n → n ≤ suc n
≤-step zero    = z≤n
≤-step (suc n) = s≤s (≤-step n)

<-irrefl : ∀ n → ¬ (n < n)
<-irrefl (suc n) (s≤s p) = <-irrefl n p

-- A step that is not a plateau is a strict increase.
≤-≢ : ∀ {m n} → m ≤ n → ¬ (m ≡ n) → m < n
≤-≢ {zero}  {zero}  z≤n     ne = ⊥-elim (ne refl)
  where ⊥-elim : ∀ {A : Set} → ⊥ → A
        ⊥-elim ()
≤-≢ {zero}  {suc n} z≤n     ne = s≤s z≤n
≤-≢ {suc m} {suc n} (s≤s p) ne = s≤s (≤-≢ p (λ e → ne (cong suc e)))

_≟_ : (m n : Nat) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no λ ()
suc m ≟ zero  = no λ ()
suc m ≟ suc n with m ≟ n
... | yes refl = yes refl
... | no  ne   = no λ { refl → ne refl }

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-identityʳ : ∀ a → a + 0 ≡ a
+-identityʳ zero    = refl
+-identityʳ (suc a) = cong suc (+-identityʳ a)

+-suc : ∀ a b → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-identityʳ b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

+-interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-interchange a b c d =
  (a + b) + (c + d)  ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d))  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
  a + ((b + c) + d)  ≡⟨ cong (λ t → a + (t + d)) (+-comm b c) ⟩
  a + ((c + b) + d)  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
  a + (c + (b + d))  ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)  ∎

+-monoʳ-≤ : ∀ a {m n} → m ≤ n → a + m ≤ a + n
+-monoʳ-≤ zero    p = p
+-monoʳ-≤ (suc a) p = s≤s (+-monoʳ-≤ a p)

+-monoˡ-≤ : ∀ {m n} c → m ≤ n → m + c ≤ n + c
+-monoˡ-≤ {m} {n} c p rewrite +-comm m c | +-comm n c = +-monoʳ-≤ c p

*-distribʳ : ∀ x y z → (y + z) * x ≡ y * x + z * x
*-distribʳ x zero    z = refl
*-distribʳ x (suc y) z = trans (cong (x +_) (*-distribʳ x y z)) (sym (+-assoc x (y * x) (z * x)))

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n = cong suc
  (n + m * suc n      ≡⟨ cong (n +_) (*-suc m n) ⟩
   n + (m + m * n)    ≡⟨ sym (+-assoc n m (m * n)) ⟩
   (n + m) + m * n    ≡⟨ cong (_+ m * n) (+-comm n m) ⟩
   (m + n) + m * n    ≡⟨ +-assoc m n (m * n) ⟩
   m + (n + m * n)    ∎)

*-distribˡ : ∀ x y z → x * (y + z) ≡ x * y + x * z
*-distribˡ zero    y z = refl
*-distribˡ (suc x) y z =
  (y + z) + x * (y + z)        ≡⟨ cong ((y + z) +_) (*-distribˡ x y z) ⟩
  (y + z) + (x * y + x * z)    ≡⟨ +-interchange y z (x * y) (x * z) ⟩
  (y + x * y) + (z + x * z)    ∎

------------------------------------------------------------------------
-- Part 1. Limits

-- The distance between two naturals.
dist : Nat → Nat → Nat
dist zero    n       = n
dist (suc m) zero    = suc m
dist (suc m) (suc n) = dist m n

dist-zero : ∀ m n → dist m n ≤ 0 → m ≡ n
dist-zero zero    zero    _ = refl
dist-zero (suc m) (suc n) p = cong suc (dist-zero m n p)
dist-zero zero    (suc n) ()
dist-zero (suc m) zero    ()

dist-self : ∀ n → dist n n ≡ 0
dist-self zero    = refl
dist-self (suc n) = dist-self n

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

≤-maxˡ : ∀ m n → m ≤ max m n
≤-maxˡ zero    n       = z≤n
≤-maxˡ (suc m) zero    = ≤-refl (suc m)
≤-maxˡ (suc m) (suc n) = s≤s (≤-maxˡ m n)

≤-maxʳ : ∀ m n → n ≤ max m n
≤-maxʳ zero    n       = ≤-refl n
≤-maxʳ (suc m) zero    = z≤n
≤-maxʳ (suc m) (suc n) = s≤s (≤-maxʳ m n)

Seq : Set
Seq = Nat → Nat

-- a converges to L: for every tolerance ε, the sequence eventually stays
-- within ε of L.
Converges : Seq → Nat → Set
Converges a L = ∀ ε → Σ Nat (λ N → ∀ n → N ≤ n → dist (a n) L ≤ ε)

-- P holds from some index on.
Eventually : (Nat → Set) → Set
Eventually P = Σ Nat (λ N → ∀ n → N ≤ n → P n)

-- Over the naturals, convergence is eventual equality.
converges⇒eventually : ∀ a L → Converges a L → Eventually (λ n → a n ≡ L)
converges⇒eventually a L conv with conv 0
... | N , close = N , λ n N≤n → dist-zero (a n) L (close n N≤n)

eventually⇒converges : ∀ a L → Eventually (λ n → a n ≡ L) → Converges a L
eventually⇒converges a L (N , equal) ε = N , λ n N≤n → within (equal n N≤n)
  where
  within : ∀ {x} → x ≡ L → dist x L ≤ ε
  within refl rewrite dist-self L = z≤n

constant : ∀ c → Converges (λ _ → c) c
constant c = eventually⇒converges (λ _ → c) c (0 , λ _ _ → refl)

-- Limits are unique.
unique : ∀ a L M → Converges a L → Converges a M → L ≡ M
unique a L M cL cM with converges⇒eventually a L cL | converges⇒eventually a M cM
... | N₁ , e₁ | N₂ , e₂ =
  trans (sym (e₁ (max N₁ N₂) (≤-maxˡ N₁ N₂))) (e₂ (max N₁ N₂) (≤-maxʳ N₁ N₂))

-- Dropping or adding a first term does not change the limit.
tail : ∀ a L → Converges a L → Converges (λ n → a (suc n)) L
tail a L conv ε with conv ε
... | N , close = N , λ n N≤n → close (suc n) (≤-trans N≤n (≤-step n))

cons : ∀ x a L → Converges a L → Converges (λ { zero → x ; (suc n) → a n }) L
cons x a L conv ε with conv ε
... | N , close = suc N , λ { (suc n) (s≤s N≤n) → close n N≤n }

-- The algebra of limits: any binary operation on the naturals preserves
-- limits, since every operation on a discrete space is continuous. Sums
-- and products are instances.
lift : ∀ (_⊙_ : Nat → Nat → Nat) a b L M → Converges a L → Converges b M →
       Converges (λ n → a n ⊙ b n) (L ⊙ M)
lift _⊙_ a b L M cA cB with converges⇒eventually a L cA | converges⇒eventually b M cB
... | N₁ , e₁ | N₂ , e₂ = eventually⇒converges _ _ (max N₁ N₂ , λ n p →
  cong₂ _⊙_ (e₁ n (≤-trans (≤-maxˡ N₁ N₂) p)) (e₂ n (≤-trans (≤-maxʳ N₁ N₂) p)))

limit-+ : ∀ a b L M → Converges a L → Converges b M → Converges (λ n → a n + b n) (L + M)
limit-+ = lift _+_

limit-* : ∀ a b L M → Converges a L → Converges b M → Converges (λ n → a n * b n) (L * M)
limit-* = lift _*_

------------------------------------------------------------------------
-- Part 2. Bounded monotone sequences

Monotone : Seq → Set
Monotone a = ∀ n → a n ≤ a (suc n)

Bounded : Seq → Nat → Set
Bounded a B = ∀ n → a n ≤ B

-- A plateau at n: the sequence does not grow from n to n + 1.
Plateau : Seq → Nat → Set
Plateau a n = a n ≡ a (suc n)

-- A monotone sequence bounded by B has a plateau in every window
-- [N, N + B]: it can only rise B times. The witness is computed by
-- searching the window, so this is constructive. (That the sequence is
-- eventually constant is the classical version; a program cannot find
-- the point from which it stays constant.)
plateau : ∀ a B → Monotone a → Bounded a B →
          ∀ N → Σ Nat (λ k → (k ≤ B) × Plateau a (N + k))
plateau a B up bounded N = search B N (+-monoˡ-≤ B (z≤n {a N}))
  where
  -- r bounds the remaining room: B ≤ a n + r.
  search : ∀ r n → B ≤ a n + r → Σ Nat (λ k → (k ≤ r) × Plateau a (n + k))
  search r n room with a n ≟ a (suc n)
  ... | yes same = 0 , (z≤n ,ˣ subst-plateau same)
    where
    subst-plateau : Plateau a n → Plateau a (n + 0)
    subst-plateau p rewrite +-identityʳ n = p
  ... | no differ with ≤-≢ (up n) differ
  search zero    n room | no differ | rises =
    ⊥-elim (<-irrefl (a n) (≤-trans rises (≤-trans (bounded (suc n))
             (subst-room room))))
    where
    ⊥-elim : ∀ {A : Set} → ⊥ → A
    ⊥-elim ()
    subst-room : B ≤ a n + 0 → B ≤ a n
    subst-room p rewrite +-identityʳ (a n) = p
  search (suc r) n room | no differ | rises with search r (suc n) room′
    where
    room′ : B ≤ a (suc n) + r
    room′ = ≤-trans room (subst-+ (+-monoˡ-≤ r rises))
      where
      subst-+ : suc (a n) + r ≤ a (suc n) + r → a n + suc r ≤ a (suc n) + r
      subst-+ p rewrite +-suc (a n) r = p
  ... | k , (k≤r ,ˣ flat) = suc k , (s≤s k≤r ,ˣ shift flat)
    where
    shift : Plateau a (suc n + k) → Plateau a (n + suc k)
    shift p rewrite +-suc n k = p

-- A strictly increasing sequence is therefore unbounded.
unbounded : ∀ a → (∀ n → a n < a (suc n)) → ∀ B → ¬ Bounded a B
unbounded a strict B bounded
  with plateau a B (λ n → ≤-trans (≤-step (a n)) (strict n)) bounded 0
... | k , (_ ,ˣ flat) = <-irrefl (a (0 + k)) (subst (strict (0 + k)) flat)
  where
  subst : ∀ {x y z} → x < y → z ≡ y → x < z
  subst p refl = p

------------------------------------------------------------------------
-- Part 3. Discrete calculus

-- ∑ f n is f 0 + … + f (n − 1).
∑ : Seq → Nat → Nat
∑ f zero    = 0
∑ f (suc n) = ∑ f n + f n

-- The difference operator.
Δ : Seq → Seq
Δ f n = f (suc n) - f n

∸-+ : ∀ {m n} → m ≤ n → (n - m) + m ≡ n
∸-+ {n = n} z≤n = +-identityʳ n
∸-+ {suc m} {suc n} (s≤s p) = trans (+-suc (n - m) m) (cong suc (∸-+ p))

-- The fundamental theorem: for an increasing f, the differences sum to
-- the total change.
telescope : ∀ f → Monotone f → ∀ n → ∑ (Δ f) n + f 0 ≡ f n
telescope f up zero    = refl
telescope f up (suc n) =
  (∑ (Δ f) n + Δ f n) + f 0  ≡⟨ +-assoc (∑ (Δ f) n) (Δ f n) (f 0) ⟩
  ∑ (Δ f) n + (Δ f n + f 0)  ≡⟨ cong (∑ (Δ f) n +_) (+-comm (Δ f n) (f 0)) ⟩
  ∑ (Δ f) n + (f 0 + Δ f n)  ≡⟨ sym (+-assoc (∑ (Δ f) n) (f 0) (Δ f n)) ⟩
  (∑ (Δ f) n + f 0) + Δ f n  ≡⟨ cong (_+ Δ f n) (telescope f up n) ⟩
  f n + Δ f n                ≡⟨ +-comm (f n) (Δ f n) ⟩
  Δ f n + f n                ≡⟨ ∸-+ (up n) ⟩
  f (suc n)                  ∎

-- Summation by parts, the discrete analogue of integration by parts. A
-- sequence is given by its start and its increments: F n = c + ∑ d n.
integral : Nat → Seq → Seq
integral c d n = c + ∑ d n

integral-suc : ∀ c d n → integral c d (suc n) ≡ integral c d n + d n
integral-suc c d n = sym (+-assoc c (∑ d n) (d n))

by-parts : ∀ c d e g n →
  integral c d n * integral e g n
    ≡ c * e + ∑ (λ i → d i * integral e g (suc i) + integral c d i * g i) n
by-parts c d e g zero =
  trans (cong₂ _*_ (+-identityʳ c) (+-identityʳ e)) (sym (+-identityʳ (c * e)))
by-parts c d e g (suc n) =
  F′ * G′                                   ≡⟨ cong (_* G′) (integral-suc c d n) ⟩
  (F + d n) * G′                            ≡⟨ *-distribʳ G′ F (d n) ⟩
  F * G′ + d n * G′                         ≡⟨ cong (λ t → F * t + d n * G′) (integral-suc e g n) ⟩
  F * (G + g n) + d n * G′                  ≡⟨ cong (_+ d n * G′) (*-distribˡ F G (g n)) ⟩
  (F * G + F * g n) + d n * G′              ≡⟨ +-assoc (F * G) (F * g n) (d n * G′) ⟩
  F * G + (F * g n + d n * G′)              ≡⟨ cong₂ _+_ (by-parts c d e g n) (+-comm (F * g n) (d n * G′)) ⟩
  (c * e + S) + (d n * G′ + F * g n)        ≡⟨ +-assoc (c * e) S (d n * G′ + F * g n) ⟩
  c * e + (S + (d n * G′ + F * g n))        ∎
  where
  F  = integral c d n
  F′ = integral c d (suc n)
  G  = integral e g n
  G′ = integral e g (suc n)
  S  = ∑ (λ i → d i * integral e g (suc i) + integral c d i * g i) n

-- Classical sums. The odd numbers add up to the squares.
odd-sum : ∀ n → ∑ (λ i → suc (i + i)) n ≡ n * n
odd-sum zero    = refl
odd-sum (suc n) =
  ∑ (λ i → suc (i + i)) n + suc (n + n)   ≡⟨ cong (_+ suc (n + n)) (odd-sum n) ⟩
  n * n + suc (n + n)                     ≡⟨ +-suc (n * n) (n + n) ⟩
  suc (n * n + (n + n))                   ≡⟨ cong suc (+-comm (n * n) (n + n)) ⟩
  suc ((n + n) + n * n)                   ≡⟨ cong suc (+-assoc n n (n * n)) ⟩
  suc (n + (n + n * n))                   ≡⟨ cong (λ t → suc (n + t)) (sym (*-suc n n)) ⟩
  suc n * suc n                           ∎

-- Gauss: twice 0 + 1 + … + (n − 1), plus n, is n².
gauss : ∀ n → (∑ (λ i → i) n + ∑ (λ i → i) n) + n ≡ n * n
gauss zero    = refl
gauss (suc n) =
  ((G + n) + (G + n)) + suc n          ≡⟨ +-suc ((G + n) + (G + n)) n ⟩
  suc (((G + n) + (G + n)) + n)        ≡⟨ cong (λ t → suc (t + n)) (+-interchange G n G n) ⟩
  suc (((G + G) + (n + n)) + n)        ≡⟨ cong suc (+-assoc (G + G) (n + n) n) ⟩
  suc ((G + G) + ((n + n) + n))        ≡⟨ cong (λ t → suc ((G + G) + t)) (+-comm (n + n) n) ⟩
  suc ((G + G) + (n + (n + n)))        ≡⟨ cong suc (sym (+-assoc (G + G) n (n + n))) ⟩
  suc (((G + G) + n) + (n + n))        ≡⟨ cong (λ t → suc (t + (n + n))) (gauss n) ⟩
  suc (n * n + (n + n))                ≡⟨ cong suc (+-comm (n * n) (n + n)) ⟩
  suc ((n + n) + n * n)                ≡⟨ cong suc (+-assoc n n (n * n)) ⟩
  suc (n + (n + n * n))                ≡⟨ cong (λ t → suc (n + t)) (sym (*-suc n n)) ⟩
  suc n * suc n                        ∎
  where
  G = ∑ (λ i → i) n

-- A geometric series: 1 + 2 + 4 + … + 2ⁿ⁻¹ = 2ⁿ − 1.
2^ : Nat → Nat
2^ zero    = 1
2^ (suc n) = 2^ n + 2^ n

geometric : ∀ n → ∑ 2^ n + 1 ≡ 2^ n
geometric zero    = refl
geometric (suc n) =
  (∑ 2^ n + 2^ n) + 1   ≡⟨ +-assoc (∑ 2^ n) (2^ n) 1 ⟩
  ∑ 2^ n + (2^ n + 1)   ≡⟨ cong (∑ 2^ n +_) (+-comm (2^ n) 1) ⟩
  ∑ 2^ n + (1 + 2^ n)   ≡⟨ sym (+-assoc (∑ 2^ n) 1 (2^ n)) ⟩
  (∑ 2^ n + 1) + 2^ n   ≡⟨ cong (_+ 2^ n) (geometric n) ⟩
  2^ n + 2^ n           ∎

-- Checks by computation.
squares : ∑ (Δ (λ n → n * n)) 10 ≡ 100
squares = refl

-- The sequence 0, 1, 2, 3, 3, 3, … rises three times and then pauses; the
-- search finds its first plateau at index 3.
capped : Seq
capped 0 = 0
capped 1 = 1
capped 2 = 2
capped (suc (suc (suc n))) = 3

capped-monotone : Monotone capped
capped-monotone 0 = z≤n
capped-monotone 1 = s≤s z≤n
capped-monotone 2 = s≤s (s≤s z≤n)
capped-monotone (suc (suc (suc n))) = ≤-refl 3

capped-bounded : Bounded capped 3
capped-bounded 0 = z≤n
capped-bounded 1 = s≤s z≤n
capped-bounded 2 = s≤s (s≤s z≤n)
capped-bounded (suc (suc (suc n))) = ≤-refl 3

first-plateau : fst (plateau capped 3 capped-monotone capped-bounded 0) ≡ 3
first-plateau = refl
