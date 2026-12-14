{-# OPTIONS --safe --without-K #-}

-- Natural numbers, their order, and the arithmetic facts that bounds need.
module prelude.nat where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat public
  using (zero; suc; _+_; _*_)
  renaming (Nat to ℕ; _-_ to _∸_; _==_ to _==ℕ_; _<_ to _<ᵇ_)
open import prelude.equality using (sym; trans; cong)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.logic using (⊥; ¬_)

infix 4 _≤_ _<_ _≤ᵇ_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

_≤ᵇ_ : ℕ → ℕ → Bool
m ≤ᵇ n = m <ᵇ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

n≤1+n : ∀ n → n ≤ suc n
n≤1+n n = ≤-step ≤-refl

≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
≤-pred (s≤s p) = p

¬1+n≤n : ∀ {n} → ¬ (suc n ≤ n)
¬1+n≤n {suc n} (s≤s p) = ¬1+n≤n p

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

n≤m+n : ∀ m n → n ≤ m + n
n≤m+n zero n = ≤-refl
n≤m+n (suc m) n = ≤-step (n≤m+n m n)

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
+-assoc zero m n = refl
+-assoc (suc l) m n = cong suc (+-assoc l m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ {b = b} z≤n q = ≤-trans q (n≤m+n b _)
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

-- The Boolean order agrees with the inductive one.
≤ᵇ⇒≤ : ∀ m n → (m ≤ᵇ n) ≡ true → m ≤ n
≤ᵇ⇒≤ zero n p = z≤n
≤ᵇ⇒≤ (suc m) zero ()
≤ᵇ⇒≤ (suc m) (suc n) p = s≤s (≤ᵇ⇒≤ m n p)

≤⇒≤ᵇ : ∀ {m n} → m ≤ n → (m ≤ᵇ n) ≡ true
≤⇒≤ᵇ {zero} z≤n = refl
≤⇒≤ᵇ (s≤s p) = ≤⇒≤ᵇ p

max : ℕ → ℕ → ℕ
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

min : ℕ → ℕ → ℕ
min zero n = zero
min (suc m) zero = zero
min (suc m) (suc n) = suc (min m n)

m≤max : ∀ m n → m ≤ max m n
m≤max zero n = z≤n
m≤max (suc m) zero = ≤-refl
m≤max (suc m) (suc n) = s≤s (m≤max m n)

n≤max : ∀ m n → n ≤ max m n
n≤max zero n = ≤-refl
n≤max (suc m) zero = z≤n
n≤max (suc m) (suc n) = s≤s (n≤max m n)

max-lub : ∀ {m n k} → m ≤ k → n ≤ k → max m n ≤ k
max-lub {zero} p q = q
max-lub {suc m} {zero} p q = p
max-lub {suc m} {suc n} (s≤s p) (s≤s q) = s≤s (max-lub p q)

min≤left : ∀ m n → min m n ≤ m
min≤left zero n = z≤n
min≤left (suc m) zero = z≤n
min≤left (suc m) (suc n) = s≤s (min≤left m n)

-- Decidable equality of naturals.
infix 4 _≟ℕ_

_≟ℕ_ : DecEq ℕ
zero ≟ℕ zero = yes refl
zero ≟ℕ suc n = no (λ ())
suc m ≟ℕ zero = no (λ ())
suc m ≟ℕ suc n with m ≟ℕ n
... | yes refl = yes refl
... | no ¬p = no (λ { refl → ¬p refl })

-- The Boolean equality agrees with propositional equality.
==ℕ-sound : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
==ℕ-sound zero zero p = refl
==ℕ-sound zero (suc n) ()
==ℕ-sound (suc m) zero ()
==ℕ-sound (suc m) (suc n) p = cong suc (==ℕ-sound m n p)

==ℕ-refl : ∀ n → (n ==ℕ n) ≡ true
==ℕ-refl zero = refl
==ℕ-refl (suc n) = ==ℕ-refl n
