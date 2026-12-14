module binary_search where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Binary search on a sorted array, given as a function from indices to
-- values. The window [lo, lo + 2ᵏ) halves at each step, so the recursion
-- is structural on k and needs no fuel.
--
--   1. Exact search: a returned index holds the key (soundness), and on a
--      sorted array a key in the window is always found (completeness).
--   2. Lower bound: the first index whose value is at least the key, the
--      insertion point that keeps the array sorted. It is characterized
--      completely: every earlier index holds a smaller value, and the
--      index itself, if inside the window, holds a value at least the key.

------------------------------------------------------------------------
-- Preliminaries

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A   → Dec A
  no  : ¬ A → Dec A

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

infix 4 _≤_ _<_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-trans : ∀ {m n p} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ (s≤s z≤n)     = z≤n
<⇒≤ (s≤s (s≤s p)) = s≤s (<⇒≤ (s≤s p))

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

+-monoʳ : ∀ l {m n} → m ≤ n → l + m ≤ l + n
+-monoʳ zero    p = p
+-monoʳ (suc l) p = s≤s (+-monoʳ l p)

+-cancelˡ-< : ∀ m {e n} → m + e < m + n → e < n
+-cancelˡ-< zero    p       = p
+-cancelˡ-< (suc m) (s≤s p) = +-cancelˡ-< m p

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

_≤?_ : ∀ m n → Dec (m ≤ n)
zero  ≤? n     = yes z≤n
suc m ≤? zero  = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

_≟_ : ∀ (m n : Nat) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no (λ ())
suc m ≟ zero  = no (λ ())
suc m ≟ suc n with m ≟ n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ { refl → ¬p refl })

-- d lies below m, or is m plus some e.
split : ∀ m d → (d < m) ⊎ Σ Nat (λ e → d ≡ m + e)
split zero    d       = inj₂ (d , refl)
split (suc m) zero    = inj₁ (s≤s z≤n)
split (suc m) (suc d) with split m d
... | inj₁ p       = inj₁ (s≤s p)
... | inj₂ (e , p) = inj₂ (e , cong suc p)

2^_ : Nat → Nat
2^ zero  = 1
2^ suc k = 2^ k + 2^ k

2^-positive : ∀ k → 0 < 2^ k
2^-positive zero    = s≤s z≤n
2^-positive (suc k) = ≤-trans (2^-positive k) (m≤m+n (2^ k) (2^ k))

-- Search the window [lo, lo + 2ᵏ) of a sorted array for a key. Each step
-- halves the window, so the recursion is structural on k: there is no fuel.
module Search (a : Nat → Nat) (key : Nat) where
  search : Nat → Nat → Maybe Nat
  search zero lo with a lo ≟ key
  ... | yes _ = just lo
  ... | no  _ = nothing
  search (suc k) lo with a (lo + 2^ k) ≤? key
  ... | yes _ = search k (lo + 2^ k)
  ... | no  _ = search k lo

  -- Soundness: a returned index holds the key.
  sound : ∀ k lo {i} → search k lo ≡ just i → a i ≡ key
  sound zero lo p with a lo ≟ key
  sound zero lo refl | yes e = e
  sound zero lo ()   | no  _
  sound (suc k) lo p with a (lo + 2^ k) ≤? key
  ... | yes _ = sound k (lo + 2^ k) p
  ... | no  _ = sound k lo p

  data Found : Maybe Nat → Set where
    found : ∀ {i} → Found (just i)

  -- Completeness: on a sorted array, a key in the window is found.
  complete : (∀ {i j} → i ≤ j → a i ≤ a j) →
             ∀ k lo d → d < 2^ k → a (lo + d) ≡ key → Found (search k lo)
  complete sorted zero lo zero (s≤s z≤n) e with a lo ≟ key
  ... | yes _ = found
  ... | no ¬e = ⊥-elim (¬e (trans (cong a (sym (+-identityʳ lo))) e))
    where ⊥-elim : ∀ {A : Set} → ⊥ → A
          ⊥-elim ()
  complete sorted (suc k) lo d d< e with a (lo + 2^ k) ≤? key | split (2^ k) d
  ... | yes p | inj₁ d<m =
    complete sorted k (lo + 2^ k) 0 (2^-positive k)
      (trans (cong a (+-identityʳ (lo + 2^ k)))
        (≤-antisym p (subst (_≤ a (lo + 2^ k)) e (sorted (+-monoʳ lo (<⇒≤ d<m))))))
  ... | yes p | inj₂ (f , refl) =
    complete sorted k (lo + 2^ k) f (+-cancelˡ-< (2^ k) d<)
      (trans (cong a (+-assoc lo (2^ k) f)) e)
  ... | no ¬p | inj₁ d<m = complete sorted k lo d d<m e
  ... | no ¬p | inj₂ (f , refl) with ¬p (subst (a (lo + 2^ k) ≤_) e
                                          (sorted (+-monoʳ lo (m≤m+n (2^ k) f))))
  ... | ()

  -- So a failed search proves the key absent from the window.
  absent : (∀ {i j} → i ≤ j → a i ≤ a j) →
           ∀ k lo → search k lo ≡ nothing → ∀ d → d < 2^ k → ¬ (a (lo + d) ≡ key)
  absent sorted k lo none d d< e with search k lo | complete sorted k lo d d< e
  absent sorted k lo () d d< e | just _ | found

------------------------------------------------------------------------
-- Part 2. The lower bound

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-irrefl : ∀ {n} → n < n → ⊥
≤-irrefl (s≤s p) = ≤-irrefl p

-- A refuted comparison gives the strict opposite.
≰⇒> : ∀ {m n} → ¬ (m ≤ n) → n < m
≰⇒> {zero}  {n}     ¬p = ⊥-elim (¬p z≤n)
≰⇒> {suc m} {zero}  ¬p = s≤s z≤n
≰⇒> {suc m} {suc n} ¬p = s≤s (≰⇒> (λ p → ¬p (s≤s p)))

-- A bound is reached or not yet reached.
≤⇒<⊎≡ : ∀ {m n} → m ≤ n → (m < n) ⊎ (m ≡ n)
≤⇒<⊎≡ {n = zero}  z≤n     = inj₂ refl
≤⇒<⊎≡ {n = suc n} z≤n     = inj₁ (s≤s z≤n)
≤⇒<⊎≡             (s≤s p) with ≤⇒<⊎≡ p
... | inj₁ q = inj₁ (s≤s q)
... | inj₂ q = inj₂ (cong suc q)

+-one : ∀ n → n + 1 ≡ suc n
+-one zero    = refl
+-one (suc n) = cong suc (+-one n)

-- Both halves of the window [lo, lo + 2ᵏ⁺¹).
halves : ∀ lo k → (lo + 2^ k) + 2^ k ≡ lo + 2^ suc k
halves lo k = +-assoc lo (2^ k) (2^ k)

module LowerBound (a : Nat → Nat) (key : Nat) where
  -- The first index in [lo, lo + 2ᵏ] whose value is at least the key.
  -- The middle element decides which half holds it.
  lb : Nat → Nat → Nat
  lb zero lo with key ≤? a lo
  ... | yes _ = lo
  ... | no  _ = suc lo
  lb (suc k) lo with key ≤? a (lo + 2^ k)
  ... | yes _ = lb k lo
  ... | no  _ = lb k (lo + 2^ k)

  -- The specification of the answer r for the window [lo, lo + 2ᵏ).
  record IsLowerBound (k lo r : Nat) : Set where
    field
      from   : lo ≤ r
      upto   : r ≤ lo + 2^ k
      before : ∀ j → lo ≤ j → j < r → a j < key
      at     : r < lo + 2^ k → key ≤ a r

  lb-correct : (∀ {i j} → i ≤ j → a i ≤ a j) → ∀ k lo → IsLowerBound k lo (lb k lo)
  lb-correct sorted zero lo with key ≤? a lo
  ... | yes p = record
    { from   = ≤-refl
    ; upto   = m≤m+n lo 1
    ; before = λ j lo≤j j<lo → ⊥-elim (≤-irrefl (≤-trans j<lo lo≤j))
    ; at     = λ _ → p
    }
  ... | no ¬p = record
    { from   = ≤-step ≤-refl
    ; upto   = subst (suc lo ≤_) (sym (+-one lo)) ≤-refl
    ; before = λ j lo≤j j<suc → subst (λ i → a i < key)
                 (≤-antisym lo≤j (≤-pred j<suc)) (≰⇒> ¬p)
    ; at     = λ r< → ⊥-elim (≤-irrefl (subst (suc lo <_) (+-one lo) r<))
    }
    where
      ≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
      ≤-pred (s≤s p) = p
  lb-correct sorted (suc k) lo with key ≤? a (lo + 2^ k)
  ... | yes p = record
    { from   = IsLowerBound.from ih
    ; upto   = ≤-trans (IsLowerBound.upto ih) (+-monoʳ lo (m≤m+n (2^ k) (2^ k)))
    ; before = IsLowerBound.before ih
    ; at     = λ _ → at′ (≤⇒<⊎≡ (IsLowerBound.upto ih))
    }
    where
      ih = lb-correct sorted k lo
      at′ : (lb k lo < lo + 2^ k) ⊎ (lb k lo ≡ lo + 2^ k) → key ≤ a (lb k lo)
      at′ (inj₁ r<) = IsLowerBound.at ih r<
      at′ (inj₂ r≡) = subst (λ i → key ≤ a i) (sym r≡) p
  ... | no ¬p = record
    { from   = ≤-trans (m≤m+n lo (2^ k)) (IsLowerBound.from ih)
    ; upto   = subst (lb k mid ≤_) (halves lo k) (IsLowerBound.upto ih)
    ; before = before′
    ; at     = λ r< → IsLowerBound.at ih (subst (lb k mid <_) (sym (halves lo k)) r<)
    }
    where
      mid = lo + 2^ k
      ih  = lb-correct sorted k mid
      -- Left of the middle, sortedness bounds every value by the middle one.
      before′ : ∀ j → lo ≤ j → j < lb k mid → a j < key
      before′ j lo≤j j<r with mid ≤? j
      ... | yes mid≤j = IsLowerBound.before ih j mid≤j j<r
      ... | no  j<mid = ≤-trans (s≤s (sorted (<⇒≤ (≰⇒> j<mid)))) (≰⇒> ¬p)

-- The perfect squares, searched in the window [0, 16).
square : Nat → Nat
square i = i * i

root-of-49 : Search.search square 49 4 0 ≡ just 7
root-of-49 = refl

no-root-of-50 : Search.search square 50 4 0 ≡ nothing
no-root-of-50 = refl

-- 50 would be inserted at index 8, between 49 = 7² and 64 = 8².
insert-50 : LowerBound.lb square 50 4 0 ≡ 8
insert-50 = refl

insert-49 : LowerBound.lb square 49 4 0 ≡ 7
insert-49 = refl
