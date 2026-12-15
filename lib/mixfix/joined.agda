{-# OPTIONS --safe --without-K #-}

module joined where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Two parts joined around an open hole

-- A token such as ,_] is two parts of [_,_] written with the hole between
-- them left open. It is read as three tokens: the first part, a mark that
-- stands in the hole, and the second part. Each of the three remembers the
-- position of the token it came from, so that a sequence that cannot be read
-- is reported where it was written.

data Token : Set where
  plain joined : Token

infixr 5 _∷_

data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

length : ∀ {A} → List A → ℕ
length [] = 0
length (x ∷ xs) = suc (length xs)

------------------------------------------------------------------------

-- The remembered positions of the expanded sequence, counting from i.
expand : ℕ → List Token → List ℕ
expand i [] = []
expand i (plain ∷ ts) = i ∷ expand (suc i) ts
expand i (joined ∷ ts) = i ∷ i ∷ i ∷ expand (suc i) ts

joins : List Token → ℕ
joins [] = 0
joins (plain ∷ ts) = joins ts
joins (joined ∷ ts) = suc (joins ts)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

-- Each joined token adds two tokens, and nothing else changes.
expand-length : ∀ i ts →
                length (expand i ts) ≡ length ts + (joins ts + joins ts)
expand-length i [] = refl
expand-length i (plain ∷ ts) rewrite expand-length (suc i) ts = refl
expand-length i (joined ∷ ts)
  rewrite expand-length (suc i) ts
        | +-suc (joins ts) (joins ts)
        | +-suc (length ts) (suc (joins ts + joins ts))
        | +-suc (length ts) (joins ts + joins ts) = refl

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-+ : ∀ m n → m ≤ m + n
≤-+ zero n = z≤n
≤-+ (suc m) n = s≤s (≤-+ m n)

-- A position p of a sequence that starts at lo and ends before hi.
record Between (lo hi p : ℕ) : Set where
  constructor _,_
  field
    lower : lo ≤ p
    upper : suc p ≤ hi

data All (P : ℕ → Set) : List ℕ → Set where
  [] : All P []
  _∷_ : ∀ {p ps} → P p → All P ps → All P (p ∷ ps)

≤-pred : ∀ {m n} → suc m ≤ n → m ≤ n
≤-pred (s≤s p) = ≤-step p

lower-step : ∀ {lo hi ps} → All (Between (suc lo) hi) ps → All (Between lo hi) ps
lower-step [] = []
lower-step ((l , u) ∷ ps) = (≤-pred l , u) ∷ lower-step ps

-- The first token of a sequence of 1 + n tokens that starts at i.
first : ∀ i n → Between i (i + suc n) i
first i n rewrite +-suc i n = ≤-refl i , s≤s (≤-+ i n)

-- Every remembered position is a position of the sequence as it was given.
expand-within : ∀ i ts → All (Between i (i + length ts)) (expand i ts)
expand-within i [] = []
expand-within i (plain ∷ ts) = first i (length ts) ∷ rest
  where
  rest : All (Between i (i + suc (length ts))) (expand (suc i) ts)
  rest rewrite +-suc i (length ts) = lower-step (expand-within (suc i) ts)
expand-within i (joined ∷ ts) =
  first i (length ts) ∷ first i (length ts) ∷ first i (length ts) ∷ rest
  where
  rest : All (Between i (i + suc (length ts))) (expand (suc i) ts)
  rest rewrite +-suc i (length ts) = lower-step (expand-within (suc i) ts)
