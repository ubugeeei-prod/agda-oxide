{-# OPTIONS --safe --without-K #-}

module hir_output where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A successful traversal budgets each emission in the input order.
data Fits : Nat → List Nat → Set where
  empty : ∀ {remaining} → Fits remaining []
  emit : ∀ {remaining first rest} →
    Fits remaining rest → Fits (suc remaining) (first ∷ rest)

budget : ∀ remaining emissions → Maybe (Fits remaining emissions)
budget remaining [] = just empty
budget zero (first ∷ rest) = nothing
budget (suc remaining) (first ∷ rest) with budget remaining rest
... | nothing = nothing
... | just fits = just (emit fits)

render : ∀ {remaining emissions} → Fits remaining emissions → List Nat
render empty = []
render (emit {first = first} smaller) = first ∷ render smaller

preserve-order : ∀ {remaining emissions} (fits : Fits remaining emissions) →
  render fits ≡ emissions
preserve-order empty = refl
preserve-order (emit smaller) rewrite preserve-order smaller = refl

zero-budget-rejects-nonempty : ∀ first rest →
  budget zero (first ∷ rest) ≡ nothing
zero-budget-rejects-nonempty first rest = refl

-- `reserve` refuses an emission of `length` bytes when
-- `length > max_bytes - used`, a test without a sum that cannot overflow.
-- With `used ≤ max_bytes`, the model proves that a run of emissions
-- succeeds exactly when their total fits, that it then uses exactly that
-- total, and that the used length never passes the limit. `-` is truncated
-- subtraction, which matches OCaml's because `used ≤ max_bytes`.

open import Agda.Builtin.Nat using (_+_; _-_) renaming (_<_ to _<ᵇ_)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

total : List Nat → Nat
total [] = 0
total (n ∷ ns) = n + total ns

-- The bytes used after the emissions, or a refusal.
emit-all : (used max : Nat) → List Nat → Maybe Nat
emit-all used max [] = just used
emit-all used max (n ∷ ns) with n <ᵇ suc (max - used)
... | true = emit-all (used + n) max ns
... | false = nothing

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
≡-≤ {m} refl = ≤-refl m

≤-plus : ∀ m n → m ≤ m + n
≤-plus zero n = z≤n
≤-plus (suc m) n = s≤s (≤-plus m n)

data ⊥ : Set where

-- The refusal test without a sum is the test with one.
fits : ∀ used max n → used ≤ max → (n <ᵇ suc (max - used)) ≡ true → used + n ≤ max
fits zero max zero z≤n p = z≤n
fits zero (suc max) (suc n) z≤n p = s≤s (fits zero max n z≤n p)
fits (suc used) (suc max) n (s≤s below) p = s≤s (fits used max n below p)

refuses : ∀ used max n → used ≤ max → (n <ᵇ suc (max - used)) ≡ false → used + n ≤ max → ⊥
refuses zero zero (suc n) z≤n p ()
refuses zero (suc max) zero z≤n () q
refuses zero (suc max) (suc n) z≤n p (s≤s q) = refuses zero max n z≤n p q
refuses (suc used) (suc max) n (s≤s below) p (s≤s q) = refuses used max n below p q

data Σ′ (A B : Set) : Set where
  pair : A → B → Σ′ A B

plus-≤ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
plus-≤ zero p = p
plus-≤ (suc k) p = s≤s (plus-≤ k p)

-- A successful run used exactly the total and stayed within the limit …
emit-sound : ∀ used max ns u → used ≤ max → emit-all used max ns ≡ just u →
  Σ′ (u ≡ used + total ns) (u ≤ max)
emit-sound used max [] u below refl = pair (sym (+-zero used)) below
emit-sound used max (n ∷ ns) u below result with n <ᵇ suc (max - used) in ok
... | true with emit-sound (used + n) max ns u (fits used max n below ok) result
...   | pair exact within = pair (trans exact (+-assoc used n (total ns))) within
emit-sound used max (n ∷ ns) u below () | false

-- … and a run whose total fits succeeds.
emit-complete : ∀ used max ns → used + total ns ≤ max →
  emit-all used max ns ≡ just (used + total ns)
emit-complete used max [] fit = cong just (sym (+-zero used))
emit-complete used max (n ∷ ns) fit with n <ᵇ suc (max - used) in ok
... | true =
  trans (emit-complete (used + n) max ns (≤-trans (≡-≤ (+-assoc used n (total ns))) fit))
    (cong just (+-assoc used n (total ns)))
... | false
  with refuses used max n (≤-trans (≤-plus used (n + total ns)) fit) ok
         (≤-trans (plus-≤ used (≤-plus n (total ns))) fit)
...   | ()
