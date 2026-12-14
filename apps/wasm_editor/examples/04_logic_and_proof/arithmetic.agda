module arithmetic where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality is a congruence

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Equational reasoning: a chain of steps, each with its justification

infixr 2 _≡⟨_⟩_ _≡⟨⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

-- A step that holds by computation alone.
_≡⟨⟩_ : ∀ {A : Set} (x : A) {y : A} → x ≡ y → x ≡ y
x ≡⟨⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

------------------------------------------------------------------------
-- Addition: a commutative monoid

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n =
  suc (m + n)  ≡⟨ cong suc (+-comm m n) ⟩
  suc (n + m)  ≡⟨ sym (+-suc n m) ⟩
  n + suc m    ∎

-- Swap the middle terms of a sum of four.
+-interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-interchange a b c d =
  (a + b) + (c + d)  ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d))  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
  a + ((b + c) + d)  ≡⟨ cong (λ x → a + (x + d)) (+-comm b c) ⟩
  a + ((c + b) + d)  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
  a + (c + (b + d))  ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)  ∎

-- Addition cancels on the left.
+-cancelˡ : ∀ k {m n} → k + m ≡ k + n → m ≡ n
+-cancelˡ zero    p = p
+-cancelˡ (suc k) p = +-cancelˡ k (cong pred p)
  where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n

------------------------------------------------------------------------
-- Multiplication: with addition, a commutative semiring

*-zeroʳ : ∀ n → n * zero ≡ zero
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-identityˡ : ∀ n → 1 * n ≡ n
*-identityˡ n = +-identityʳ n

*-identityʳ : ∀ n → n * 1 ≡ n
*-identityʳ zero    = refl
*-identityʳ (suc n) = cong suc (*-identityʳ n)

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n =
  suc n + m * suc n    ≡⟨ cong (suc n +_) (*-suc m n) ⟩
  suc (n + (m + m * n)) ≡⟨ cong suc (sym (+-assoc n m (m * n))) ⟩
  suc ((n + m) + m * n) ≡⟨ cong (λ x → suc (x + m * n)) (+-comm n m) ⟩
  suc ((m + n) + m * n) ≡⟨ cong suc (+-assoc m n (m * n)) ⟩
  suc (m + (n + m * n)) ∎

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n =
  n + m * n  ≡⟨ cong (n +_) (*-comm m n) ⟩
  n + n * m  ≡⟨ sym (*-suc n m) ⟩
  n * suc m  ∎

*-distribʳ-+ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ-+ zero    n p = refl
*-distribʳ-+ (suc m) n p =
  p + (m + n) * p      ≡⟨ cong (p +_) (*-distribʳ-+ m n p) ⟩
  p + (m * p + n * p)  ≡⟨ sym (+-assoc p (m * p) (n * p)) ⟩
  (p + m * p) + n * p  ∎

*-distribˡ-+ : ∀ m n p → m * (n + p) ≡ m * n + m * p
*-distribˡ-+ m n p =
  m * (n + p)    ≡⟨ *-comm m (n + p) ⟩
  (n + p) * m    ≡⟨ *-distribʳ-+ n p m ⟩
  n * m + p * m  ≡⟨ cong₂ _+_ (*-comm n m) (*-comm p m) ⟩
  m * n + m * p  ∎

*-assoc : ∀ m n p → (m * n) * p ≡ m * (n * p)
*-assoc zero    n p = refl
*-assoc (suc m) n p =
  (n + m * n) * p      ≡⟨ *-distribʳ-+ n (m * n) p ⟩
  n * p + (m * n) * p  ≡⟨ cong (n * p +_) (*-assoc m n p) ⟩
  n * p + m * (n * p)  ∎

------------------------------------------------------------------------
-- A worked identity: the square of a sum

_² : Nat → Nat
n ² = n * n

square-of-sum : ∀ a b → (a + b) ² ≡ a ² + 2 * (a * b) + b ²
square-of-sum a b =
  (a + b) * (a + b)                      ≡⟨ *-distribʳ-+ a b (a + b) ⟩
  a * (a + b) + b * (a + b)              ≡⟨ cong₂ _+_ (*-distribˡ-+ a a b) (*-distribˡ-+ b a b) ⟩
  (a * a + a * b) + (b * a + b * b)      ≡⟨ sym (+-assoc (a * a + a * b) (b * a) (b * b)) ⟩
  ((a * a + a * b) + b * a) + b * b      ≡⟨ cong (λ x → x + b * b) (+-assoc (a * a) (a * b) (b * a)) ⟩
  (a * a + (a * b + b * a)) + b * b      ≡⟨ cong (λ x → (a * a + (a * b + x)) + b * b) (*-comm b a) ⟩
  (a * a + (a * b + a * b)) + b * b      ≡⟨ cong (λ x → (a * a + (a * b + x)) + b * b) (sym (+-identityʳ (a * b))) ⟩
  a * a + 2 * (a * b) + b * b            ∎

------------------------------------------------------------------------
-- Order: ≤ is a total order compatible with the arithmetic

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {m n p} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

data Total (m n : Nat) : Set where
  m≤n : m ≤ n → Total m n
  n≤m : n ≤ m → Total m n

≤-total : ∀ m n → Total m n
≤-total zero    n       = m≤n z≤n
≤-total (suc m) zero    = n≤m z≤n
≤-total (suc m) (suc n) with ≤-total m n
... | m≤n p = m≤n (s≤s p)
... | n≤m p = n≤m (s≤s p)

-- m ≤ n exactly when n is m plus something.
≤-+ : ∀ m k → m ≤ m + k
≤-+ zero    k = z≤n
≤-+ (suc m) k = s≤s (≤-+ m k)

≤-difference : ∀ {m n} → m ≤ n → m + (n - m) ≡ n
≤-difference {n = n} z≤n = refl
≤-difference (s≤s p) = cong suc (≤-difference p)

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ {b = b} {c} {d} z≤n q = ≤-trans q (subst-≤ (+-comm d b) (≤-+ d b))
  where
    subst-≤ : ∀ {x y z} → y ≡ z → x ≤ y → x ≤ z
    subst-≤ refl p = p
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

*-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
*-mono-≤ z≤n     _ = z≤n
*-mono-≤ (s≤s p) q = +-mono-≤ q (*-mono-≤ p q)

------------------------------------------------------------------------
-- Order reasoning: chains that mix ≤ and ≡ steps

infixr 2 _≤⟨_⟩_ _≡[_]_
infix  3 _□

_≤⟨_⟩_ : ∀ x {y z} → x ≤ y → y ≤ z → x ≤ z
x ≤⟨ p ⟩ q = ≤-trans p q

_≡[_]_ : ∀ x {y z} → x ≡ y → y ≤ z → x ≤ z
x ≡[ refl ] q = q

_□ : ∀ x → x ≤ x
x □ = ≤-refl

-- A product of two numbers at most n is at most n².
product-bound : ∀ {a b n} → a ≤ n → b ≤ n → a * b ≤ n ²
product-bound {a} {b} {n} p q =
  a * b  ≤⟨ *-mono-≤ p q ⟩
  n * n  ≡[ refl ]
  n ²    □

------------------------------------------------------------------------
-- Closed instances compute by evaluation alone.

six : 2 * 3 ≡ 3 + 3
six = refl

expands : (3 + 4) ² ≡ 3 ² + 2 * (3 * 4) + 4 ²
expands = square-of-sum 3 4
