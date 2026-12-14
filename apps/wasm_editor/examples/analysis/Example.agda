module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎
_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q
_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n       _         = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- Part 1. Limits in the ε–N style, for sequences of naturals.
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

-- a converges to L: for every tolerance ε, the sequence eventually stays
-- within ε of L.
Converges : (Nat → Nat) → Nat → Set
Converges a L = ∀ ε → Σ Nat (λ N → ∀ n → N ≤ n → dist (a n) L ≤ ε)

constant : ∀ c → Converges (λ _ → c) c
constant c ε = 0 , λ n _ → subst (dist-self c)
  where
  subst : ∀ {d} → d ≡ 0 → d ≤ ε
  subst refl = z≤n

-- Dropping the first term does not change the limit.
tail : ∀ a L → Converges a L → Converges (λ n → a (suc n)) L
tail a L conv ε with conv ε
... | N , close = N , λ n N≤n → close (suc n) (≤-trans N≤n (step n))
  where
  step : ∀ n → n ≤ suc n
  step zero    = z≤n
  step (suc n) = s≤s (step n)

-- Limits are unique. Over the naturals the tolerance ε = 0 is available,
-- so convergence says the sequence is eventually equal to its limit; this
-- is what the proof uses, and it has no analogue over the reals.
unique : ∀ a L M → Converges a L → Converges a M → L ≡ M
unique a L M cL cM with cL 0 | cM 0
... | N₁ , close₁ | N₂ , close₂ =
  let n = max N₁ N₂ in
  trans (sym (dist-zero (a n) L (close₁ n (≤-maxˡ N₁ N₂))))
        (dist-zero (a n) M (close₂ n (≤-maxʳ N₁ N₂)))

-- Part 2. Discrete calculus: sums and differences of sequences.
∑ : (Nat → Nat) → Nat → Nat
∑ f zero    = 0
∑ f (suc n) = ∑ f n + f n

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-suc : ∀ a b → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    zero    = refl
+-comm zero    (suc b) = cong suc (+-comm zero b)
+-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

-- Subtracting and adding back is the identity when nothing is truncated.
∸-+ : ∀ {m n} → m ≤ n → (n - m) + m ≡ n
∸-+ {n = n} z≤n = +-comm n 0
∸-+ {suc m} {suc n} (s≤s p) = trans (+-suc (n - m) m) (cong suc (∸-+ p))

-- The fundamental theorem of discrete calculus: for an increasing f, the
-- differences sum to the total change.
Δ : (Nat → Nat) → Nat → Nat
Δ f n = f (suc n) - f n

telescope : ∀ f → (∀ n → f n ≤ f (suc n)) → ∀ n → ∑ (Δ f) n + f 0 ≡ f n
telescope f up zero    = refl
telescope f up (suc n) =
  (∑ (Δ f) n + Δ f n) + f 0  ≡⟨ +-assoc (∑ (Δ f) n) (Δ f n) (f 0) ⟩
  ∑ (Δ f) n + (Δ f n + f 0)  ≡⟨ cong (∑ (Δ f) n +_) (+-comm (Δ f n) (f 0)) ⟩
  ∑ (Δ f) n + (f 0 + Δ f n)  ≡⟨ sym (+-assoc (∑ (Δ f) n) (f 0) (Δ f n)) ⟩
  (∑ (Δ f) n + f 0) + Δ f n  ≡⟨ cong (_+ Δ f n) (telescope f up n) ⟩
  f n + Δ f n                ≡⟨ +-comm (f n) (Δ f n) ⟩
  Δ f n + f n                ≡⟨ ∸-+ (up n) ⟩
  f (suc n)                  ∎

-- The squares are increasing and their differences are the odd numbers.
square-sum : ∑ (Δ (λ n → n * n)) 10 ≡ 100
square-sum = refl
