module abstraction_and_rewriting where

-- Lesson 5: with-abstraction and rewriting.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- `_<_` from Agda.Builtin.Nat is a function returning a Bool:
-- `2 < 3` computes to true.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Step 1. `with` matches on the value of an expression that is not an
-- argument. Each `...` line is one case of that value.

filter : ∀ {A : Set} → (A → Bool) → List A → List A
filter p []       = []
filter p (x ∷ xs) with p x
... | true  = x ∷ filter p xs
... | false = filter p xs

small : List Nat
small = filter (λ n → n < 3) (5 ∷ 1 ∷ 4 ∷ 2 ∷ [])

test-filter : small ≡ 1 ∷ 2 ∷ []
test-filter = refl

-- Several expressions can be matched at once, separated by `|`.
max : Nat → Nat → Nat
max m n with m < n
... | true  = n
... | false = m

------------------------------------------------------------------------
-- Step 2. Proofs use `with` the same way. To prove something about
-- `filter p (x ∷ xs)`, match on `p x` too: in each case the definition of
-- filter computes, and the goal simplifies.

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

filter-shrinks : ∀ {A : Set} (p : A → Bool) (xs : List A) → length (filter p xs) ≤ length xs
filter-shrinks p []       = z≤n
filter-shrinks p (x ∷ xs) with p x
... | true  = s≤s (filter-shrinks p xs)
... | false = ≤-step (filter-shrinks p xs)

-- Filtering twice with the same test changes nothing more.
filter-idempotent : ∀ {A : Set} (p : A → Bool) (xs : List A) →
                    filter p (filter p xs) ≡ filter p xs
filter-idempotent p []       = refl
filter-idempotent p (x ∷ xs) with p x in eq
... | true  rewrite eq = cong (x ∷_) (filter-idempotent p xs)
... | false = filter-idempotent p xs

-- `with p x in eq` also names the equation eq : p x ≡ true (or false). In
-- the true case the goal still contains `filter p (x ∷ …)`, which needs p x
-- again; `rewrite eq` replaces p x by true there, and filter computes.

------------------------------------------------------------------------
-- Step 3. `rewrite` uses an equation to change the goal. Here the goal
-- mentions m + suc n, and +-suc turns it into suc (m + n).

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm m zero    = +-zero m
+-comm m (suc n) rewrite +-suc m n | +-comm m n = refl

-- In the last clause the goal is m + suc n ≡ suc (n + m). The first rewrite
-- makes it suc (m + n) ≡ suc (n + m), the second suc (n + m) ≡ suc (n + m),
-- and refl finishes.

------------------------------------------------------------------------
-- Step 4. `with` on a proof. Comparing two numbers can return evidence of
-- the order rather than a Bool, and the evidence is then used in a proof.

data Order (m n : Nat) : Set where
  le : m ≤ n → Order m n
  gt : suc n ≤ m → Order m n

compare : ∀ m n → Order m n
compare zero    n       = le z≤n
compare (suc m) zero    = gt (s≤s z≤n)
compare (suc m) (suc n) with compare m n
... | le p = le (s≤s p)
... | gt p = gt (s≤s p)

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

maximum : Nat → Nat → Nat
maximum m n with compare m n
... | le _ = n
... | gt _ = m

-- The proof follows the definition's `with`, so each case knows which
-- branch maximum took, together with the evidence for it.
maximum-upper : ∀ m n → m ≤ maximum m n
maximum-upper m n with compare m n
... | le p = p
... | gt p = ≤-refl m

maximum-upperʳ : ∀ m n → n ≤ maximum m n
maximum-upperʳ m n with compare m n
... | le p = ≤-refl n
... | gt p = ≤-trans (≤-step (≤-refl n)) p

------------------------------------------------------------------------
-- Step 5. Dot patterns. When matching on `refl : x ≡ y` forces y to be x,
-- the forced pattern is written `.x`.

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl px = px

shift : ∀ (m n : Nat) → m ≡ suc n → Nat
shift .(suc n) n refl = n

test-shift : shift 5 4 refl ≡ 4
test-shift = refl
