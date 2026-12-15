{-# OPTIONS --safe --without-K #-}

module static_map_words where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import static_map_placement
  using ( _∧_; cong; sym; trans; _≤_; ≤-refl; ≤-step; ≡-≤; z≤n; s≤s )

------------------------------------------------------------------------
-- Masked and shifted words stay inside the tables

-- `find_slice` reads `buckets` and `slots` with an unchecked `get`. The
-- bucket is `mixed land (Iarray.length buckets - 1)`, where the length is
-- `1 lsl k`, and a displaced slot is `Hash.int … lsr slot_shift`, where
-- `slot_shift = Sys.int_size - slot_bits` and `slots` has `1 lsl slot_bits`
-- entries. The model is a machine word as its bits, least significant
-- first, whatever its sign, with `land` bitwise and `lsr` a logical shift.
-- It proves that masking with k low ones gives a value below 2^k, that a
-- mask of k low ones is 2^k - 1, and that shifting an n-bit word right by
-- n - b gives a value below 2^b. It does not model the hash functions or
-- show that OCaml's operators are these bit operations; the conformance
-- test checks the bounds on edge words at every width.

data Word : Nat → Set where
  [] : Word zero
  _∷_ : ∀ {n} → Bool → Word n → Word (suc n)

open import Agda.Builtin.Nat using (_+_) renaming (_-_ to _∸_)

bit : Bool → Nat
bit true = 1
bit false = 0

word-value : ∀ {n} → Word n → Nat
word-value [] = 0
word-value (b ∷ w) = bit b + (word-value w + word-value w)

pow2 : Nat → Nat
pow2 zero = 1
pow2 (suc n) = pow2 n + pow2 n

infix 4 _<_
_<_ : Nat → Nat → Set
m < n = suc m ≤ n

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

+-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono {zero} {b} z≤n other = ≤-trans other (≤-plus b)
  where
  ≤-plus : ∀ b {d} → d ≤ b + d
  ≤-plus zero = ≤-refl _
  ≤-plus (suc b) = ≤-step (≤-plus b)
+-mono (s≤s one) other = s≤s (+-mono one other)

-- One more bit doubles the range.
doubled : ∀ b v p → v < p → bit b + (v + v) < p + p
doubled false v p below =
  ≤-trans (≤-step (≤-refl (suc (v + v))))
    (≡-≤ (cong suc (sym (+-suc v v))) (+-mono below below))
doubled true v p below =
  ≡-≤ (cong suc (sym (+-suc v v))) (+-mono below below)

-- Every n-bit word is below 2^n.
word-below : ∀ {n} (w : Word n) → word-value w < pow2 n
word-below [] = s≤s z≤n
word-below (b ∷ w) = doubled b (word-value w) _ (word-below w)

land : ∀ {n} → Word n → Word n → Word n
land [] [] = []
land (a ∷ as) (b ∷ bs) = (a ∧ b) ∷ land as bs

-- k low ones in an n-bit word.
ones : (k n : Nat) → Word n
ones k zero = []
ones zero (suc n) = false ∷ ones zero n
ones (suc k) (suc n) = true ∷ ones k n

∧-true : ∀ b → (b ∧ true) ≡ b
∧-true true = refl
∧-true false = refl

zeros : ∀ {n} (w : Word n) → word-value (land w (ones zero n)) ≡ 0
zeros [] = refl
zeros (true ∷ w) rewrite zeros w = refl
zeros (false ∷ w) rewrite zeros w = refl

-- `x land (2^k - 1)` is below 2^k: the bucket index is inside `buckets`.
masked-below : ∀ k {n} (w : Word n) → k ≤ n →
  word-value (land w (ones k n)) < pow2 k
masked-below zero w fits = ≡-≤ (cong suc (zeros w)) (≤-refl 1)
masked-below (suc k) (b ∷ w) (s≤s fits) rewrite ∧-true b =
  doubled b _ (pow2 k) (masked-below k w fits)

-- The mask `Iarray.length buckets - 1` with length 2^k is k low ones.
ones-value : ∀ k n → k ≤ n → suc (word-value (ones k n)) ≡ pow2 k
ones-value zero n fits = cong suc (no-ones n)
  where
  no-ones : ∀ n → word-value (ones zero n) ≡ 0
  no-ones zero = refl
  no-ones (suc n) rewrite no-ones n = refl
ones-value (suc k) (suc n) (s≤s fits) =
  trans (cong suc (sym (+-suc v v))) (cong (λ p → p + p) (ones-value k n fits))
  where
  v = word-value (ones k n)

-- Logical shift right by one: drop the low bit, fill the top with zero.
fill : ∀ {n} → Word n → Word (suc n)
fill [] = false ∷ []
fill (b ∷ w) = b ∷ fill w

shift : ∀ {n} → Word n → Word n
shift [] = []
shift (b ∷ w) = fill w

lsr : ∀ {n} → Nat → Word n → Word n
lsr zero w = w
lsr (suc s) w = lsr s (shift w)

-- The value of the bits from position s up.
above : ∀ {n} → Nat → Word n → Nat
above zero w = word-value w
above (suc s) [] = 0
above (suc s) (b ∷ w) = above s w

above-below : ∀ {n} s (w : Word n) → above s w < pow2 (n ∸ s)
above-below zero w = word-below w
above-below (suc s) [] = s≤s z≤n
above-below (suc s) (b ∷ w) = above-below s w

fill-value : ∀ {n} (w : Word n) → word-value (fill w) ≡ word-value w
fill-value [] = refl
fill-value (b ∷ w) rewrite fill-value w = refl

above-empty : ∀ s → above s [] ≡ 0
above-empty zero = refl
above-empty (suc s) = refl

above-fill : ∀ {n} s (w : Word n) → above s (fill w) ≡ above s w
above-fill zero w = fill-value w
above-fill (suc s) [] = above-empty s
above-fill (suc s) (b ∷ w) = above-fill s w

lsr-above : ∀ {n} s (w : Word n) → word-value (lsr s w) ≡ above s w
lsr-above zero w = refl
lsr-above (suc s) [] = trans (lsr-above s []) (above-empty s)
lsr-above (suc s) (b ∷ w) = trans (lsr-above s (fill w)) (above-fill s w)

∸-∸ : ∀ n b → b ≤ n → n ∸ (n ∸ b) ≡ b
∸-∸ n zero z≤n = n∸n n
  where
  n∸n : ∀ n → n ∸ n ≡ 0
  n∸n zero = refl
  n∸n (suc n) = n∸n n
∸-∸ (suc n) (suc b) (s≤s fits) = trans (∸-suc n (n ∸ b) (∸-≤ n b)) (cong suc (∸-∸ n b fits))
  where
  ∸-≤ : ∀ n b → n ∸ b ≤ n
  ∸-≤ n zero = ≤-refl n
  ∸-≤ zero (suc b) = z≤n
  ∸-≤ (suc n) (suc b) = ≤-step (∸-≤ n b)
  ∸-suc : ∀ n m → m ≤ n → suc n ∸ m ≡ suc (n ∸ m)
  ∸-suc n zero below = refl
  ∸-suc (suc n) (suc m) (s≤s below) = ∸-suc n m below

-- `x lsr (int_size - b)` is below 2^b: the slot index is inside `slots`.
shifted-below : ∀ {n} (w : Word n) b → b ≤ n → word-value (lsr (n ∸ b) w) < pow2 b
shifted-below {n} w b fits =
  ≡-≤ (cong suc (lsr-above (n ∸ b) w))
    (≤-trans (above-below (n ∸ b) w) (≡-≤ (cong pow2 (∸-∸ n b fits)) (≤-refl _)))

------------------------------------------------------------------------
-- Bucket mixing keeps every fingerprint bit

-- `bucket_index` masks `fingerprint lxor (fingerprint lsr (Sys.int_size /
-- 2))`. The model extends the word model with a bitwise `lxor` and proves
-- that this mixing step loses no information: with a shift h and an n-bit
-- word where n ≤ 3h, `y lxor (y lsr h) lxor (y lsr 2h)` recovers the
-- fingerprint. On 63-bit OCaml ints h = 31 and 63 ≤ 93, so distinct
-- fingerprints give distinct mixed words and two keys share a bucket only
-- through the mask. The proof uses that `lsr` distributes over `lxor`, that
-- shifts compose by addition, and that shifting by at least n clears the
-- word. It does not model the hash function or the mask's choice of bits,
-- and it assumes OCaml's `lxor` and `lsr` are these bitwise operations;
-- the conformance test checks the inverse on edge words.

_⊕_ : Bool → Bool → Bool
true ⊕ b = not b
  where
  not : Bool → Bool
  not true = false
  not false = true
false ⊕ b = b

lxor : ∀ {n} → Word n → Word n → Word n
lxor [] [] = []
lxor (a ∷ as) (b ∷ bs) = (a ⊕ b) ∷ lxor as bs

mix : ∀ {n} → Nat → Word n → Word n
mix h w = lxor w (lsr h w)

unmix : ∀ {n} → Nat → Word n → Word n
unmix h y = lxor (lxor y (lsr h y)) (lsr (h + h) y)

blank : ∀ n → Word n
blank n = ones zero n

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b c d} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

⊕-assoc : ∀ a b c → ((a ⊕ b) ⊕ c) ≡ (a ⊕ (b ⊕ c))
⊕-assoc true true c = ⊕-not c
  where
  ⊕-not : ∀ c → c ≡ (true ⊕ (true ⊕ c))
  ⊕-not true = refl
  ⊕-not false = refl
⊕-assoc true false c = refl
⊕-assoc false b c = refl

⊕-self : ∀ a → (a ⊕ a) ≡ false
⊕-self true = refl
⊕-self false = refl

⊕-false : ∀ a → (a ⊕ false) ≡ a
⊕-false true = refl
⊕-false false = refl

lxor-assoc : ∀ {n} (a b c : Word n) → lxor (lxor a b) c ≡ lxor a (lxor b c)
lxor-assoc [] [] [] = refl
lxor-assoc (a ∷ as) (b ∷ bs) (c ∷ cs) = cong₂ _∷_ (⊕-assoc a b c) (lxor-assoc as bs cs)

lxor-self : ∀ {n} (a : Word n) → lxor a a ≡ blank n
lxor-self [] = refl
lxor-self (a ∷ as) = cong₂ _∷_ (⊕-self a) (lxor-self as)

lxor-blank : ∀ {n} (a : Word n) → lxor a (blank n) ≡ a
lxor-blank [] = refl
lxor-blank (a ∷ as) = cong₂ _∷_ (⊕-false a) (lxor-blank as)

blank-lxor : ∀ {n} (a : Word n) → lxor (blank n) a ≡ a
blank-lxor [] = refl
blank-lxor (a ∷ as) = cong (a ∷_) (blank-lxor as)

fill-lxor : ∀ {n} (a b : Word n) → fill (lxor a b) ≡ lxor (fill a) (fill b)
fill-lxor [] [] = refl
fill-lxor (a ∷ as) (b ∷ bs) = cong ((a ⊕ b) ∷_) (fill-lxor as bs)

shift-lxor : ∀ {n} (a b : Word n) → shift (lxor a b) ≡ lxor (shift a) (shift b)
shift-lxor [] [] = refl
shift-lxor (a ∷ as) (b ∷ bs) = fill-lxor as bs

lsr-lxor : ∀ {n} s (a b : Word n) → lsr s (lxor a b) ≡ lxor (lsr s a) (lsr s b)
lsr-lxor zero a b = refl
lsr-lxor (suc s) a b = trans (cong (lsr s) (shift-lxor a b)) (lsr-lxor s (shift a) (shift b))

lsr-lsr : ∀ {n} s t (w : Word n) → lsr t (lsr s w) ≡ lsr (s + t) w
lsr-lsr zero t w = refl
lsr-lsr (suc s) t w = lsr-lsr s t (shift w)

shift-fill : ∀ {n} (w : Word n) → shift (fill w) ≡ fill (shift w)
shift-fill [] = refl
shift-fill (b ∷ w) = refl

lsr-fill : ∀ {n} s (w : Word n) → lsr s (fill w) ≡ fill (lsr s w)
lsr-fill zero w = refl
lsr-fill (suc s) w = trans (cong (lsr s) (shift-fill w)) (lsr-fill s (shift w))

shift-blank : ∀ n → shift (blank n) ≡ blank n
shift-blank zero = refl
shift-blank (suc n) = fill-blank n
  where
  fill-blank : ∀ n → fill (blank n) ≡ blank (suc n)
  fill-blank zero = refl
  fill-blank (suc n) = cong (false ∷_) (fill-blank n)

lsr-blank : ∀ s n → lsr s (blank n) ≡ blank n
lsr-blank zero n = refl
lsr-blank (suc s) n = trans (cong (lsr s) (shift-blank n)) (lsr-blank s n)

-- Shifting an n-bit word by n clears it.
lsr-width : ∀ {n} (w : Word n) → lsr n w ≡ blank n
lsr-width [] = refl
lsr-width {suc n} (b ∷ w) =
  trans (lsr-fill n w) (trans (cong fill (lsr-width w)) (shift-blank (suc n)))

-- Shifting by at least the width clears the word.
split : ∀ m k → m ≤ k → Σ Nat (λ t → k ≡ m + t)
split zero k z≤n = k , refl
split (suc m) (suc k) (s≤s below) with split m k below
... | t , equal = t , cong suc equal

lsr-past : ∀ {n} s (w : Word n) → n ≤ s → lsr s w ≡ blank n
lsr-past {n} s w wide with split n s wide
... | t , refl = trans (sym (lsr-lsr n t w)) (trans (cong (lsr t) (lsr-width w)) (lsr-blank t n))

-- `unmix` inverts the bucket mixing whenever n ≤ 3h.
unmix-mix : ∀ {n} h (w : Word n) → n ≤ (h + h) + h → unmix h (mix h w) ≡ w
unmix-mix {n} h x wide =
  trans (cong₂ (λ a b → lxor (lxor (lxor x l1) a) b) once twice)
    (trans (cong (λ a → lxor a (lxor l2 (blank n))) collapse)
      (trans (cong (lxor (lxor x l2)) (lxor-blank l2))
        (trans (lxor-assoc x l2 l2) (trans (cong (lxor x) (lxor-self l2)) (lxor-blank x)))))
  where
  l1 = lsr h x
  l2 = lsr (h + h) x
  once : lsr h (lxor x l1) ≡ lxor l1 l2
  once = trans (lsr-lxor h x l1) (cong (lxor l1) (lsr-lsr h h x))
  twice : lsr (h + h) (lxor x l1) ≡ lxor l2 (blank n)
  twice = trans (lsr-lxor (h + h) x l1)
    (cong (lxor l2) (trans (lsr-lsr h (h + h) x) (lsr-past (h + (h + h)) x
      (≡-≤ refl (≤-trans wide (≡-≤ (+-assoc h h h) (≤-refl _)))))))
    where
    +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-assoc zero b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)
  collapse : lxor (lxor x l1) (lxor l1 l2) ≡ lxor x l2
  collapse = trans (lxor-assoc x l1 (lxor l1 l2))
    (cong (lxor x) (trans (sym (lxor-assoc l1 l1 l2))
      (trans (cong (λ a → lxor a l2) (lxor-self l1)) (blank-lxor l2))))

-- Hence mixing is injective: equal mixed words come from equal fingerprints.
mix-injective : ∀ {n} h (a b : Word n) → n ≤ (h + h) + h → mix h a ≡ mix h b → a ≡ b
mix-injective h a b wide equal =
  trans (sym (unmix-mix h a wide)) (trans (cong (unmix h) equal) (unmix-mix h b wide))
