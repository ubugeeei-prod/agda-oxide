{-# OPTIONS --safe --without-K #-}

module proof_prelude where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)

-- Lemmas that many specifications need and that do not depend on any
-- implementation. A specification imports the names it uses with an
-- explicit `using` list. Both checkers find this module through the
-- include directory that `verify` adds to every specification check.

------------------------------------------------------------------------
-- Equality

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
  x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

------------------------------------------------------------------------
-- Empty, sum, and product types

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infixr 1 _⊎_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

infixr 4 _,_
infixr 2 _×_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

------------------------------------------------------------------------
-- Booleans

infixr 0 if_then_else_

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

if-true : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
if-true refl = refl

if-false : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
if-false refl = refl

-- Case analysis on a test whose outcome a proof needs.
decide : ∀ {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
decide true t f = t refl
decide false t f = f refl

true≢false : true ≡ false → ⊥
true≢false ()

------------------------------------------------------------------------
-- Natural numbers

infix 4 _≤_ _<_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- A number cannot be both within a bound and beyond it.
≤-<-absurd : ∀ {m n} → m ≤ n → n < m → ⊥
≤-<-absurd z≤n ()
≤-<-absurd (s≤s p) (s≤s q) = ≤-<-absurd p q

compare : ∀ m n → (m ≤ n) ⊎ (n < m)
compare zero n = inj₁ z≤n
compare (suc m) zero = inj₂ (s≤s z≤n)
compare (suc m) (suc n) = lift (compare m n)
  where
  lift : (m ≤ n) ⊎ (n < m) → (suc m ≤ suc n) ⊎ (suc n < suc m)
  lift (inj₁ p) = inj₁ (s≤s p)
  lift (inj₂ q) = inj₂ (s≤s q)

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

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

+-monoʳ : ∀ l {m n} → m ≤ n → l + m ≤ l + n
+-monoʳ zero p = p
+-monoʳ (suc l) p = s≤s (+-monoʳ l p)

+-monoˡ : ∀ {m n} k → m ≤ n → m + k ≤ n + k
+-monoˡ k z≤n = ≤-+ˡ k
  where
  ≤-+ˡ : ∀ k {n} → k ≤ n + k
  ≤-+ˡ k {zero} = ≤-refl k
  ≤-+ˡ k {suc n} = ≤-step (≤-+ˡ k {n})
+-monoˡ k (s≤s p) = s≤s (+-monoˡ k p)

+-cancelˡ : ∀ k {m n} → k + m ≡ k + n → m ≡ n
+-cancelˡ zero eq = eq
+-cancelˡ (suc k) eq = +-cancelˡ k (suc-injective eq)
  where
  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

*-zeroʳ : ∀ n → n * zero ≡ zero
*-zeroʳ zero = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero n = refl
*-suc (suc m) n =
  cong suc (trans (cong (n +_) (*-suc m n))
    (trans (sym (+-assoc n m (m * n)))
      (trans (cong (_+ m * n) (+-comm n m)) (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero n = sym (*-zeroʳ n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

*-distribʳ-+ : ∀ l m n → (l + m) * n ≡ l * n + m * n
*-distribʳ-+ zero m n = refl
*-distribʳ-+ (suc l) m n =
  trans (cong (n +_) (*-distribʳ-+ l m n)) (sym (+-assoc n (l * n) (m * n)))

*-distribˡ-+ : ∀ k m n → k * (m + n) ≡ k * m + k * n
*-distribˡ-+ k m n =
  trans (*-comm k (m + n))
    (trans (*-distribʳ-+ m n k)
      (cong₂ _+_ (*-comm m k) (*-comm n k)))

*-assoc : ∀ l m n → (l * m) * n ≡ l * (m * n)
*-assoc zero m n = refl
*-assoc (suc l) m n =
  trans (*-distribʳ-+ m (l * m) n) (cong (m * n +_) (*-assoc l m n))

*-monoʳ : ∀ k {m n} → m ≤ n → k * m ≤ k * n
*-monoʳ zero p = z≤n
*-monoʳ (suc k) {m} {n} p =
  ≤-trans (+-monoˡ (k * m) p) (+-monoʳ n (*-monoʳ k p))

------------------------------------------------------------------------
-- Lists

infixr 5 _++_ _ʳ++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Reverse xs onto ys.
_ʳ++_ : ∀ {A : Set} → List A → List A → List A
[] ʳ++ ys = ys
(x ∷ xs) ʳ++ ys = xs ʳ++ (x ∷ ys)

reverse : ∀ {A : Set} → List A → List A
reverse xs = xs ʳ++ []

length : ∀ {A : Set} → List A → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

length-++ : ∀ {A : Set} (xs ys : List A) →
  length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

ʳ++-ʳ++ : ∀ {A : Set} (xs ys zs : List A) →
  (xs ʳ++ ys) ʳ++ zs ≡ ys ʳ++ (xs ++ zs)
ʳ++-ʳ++ [] ys zs = refl
ʳ++-ʳ++ (x ∷ xs) ys zs = ʳ++-ʳ++ xs (x ∷ ys) zs

reverse-involutive : ∀ {A : Set} (xs : List A) → reverse (reverse xs) ≡ xs
reverse-involutive xs = trans (ʳ++-ʳ++ xs [] []) (++-identityʳ xs)
