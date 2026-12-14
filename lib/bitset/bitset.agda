{-# OPTIONS --safe --without-K #-}

module bitset where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

private
  variable
    n : Nat

-- The capacity determines the available positions. The model represents each
-- logical lane directly. The word layout of large sets is modelled at the
-- end; native tests exercise the word masks and byte offsets.
data Index : Nat → Set where
  first : Index (suc n)
  next : Index n → Index (suc n)

data Bits : Nat → Set where
  empty : Bits zero
  _∷_ : Bool → Bits n → Bits (suc n)

contains : Index n → Bits n → Bool
contains first (b ∷ _) = b
contains (next i) (_ ∷ bs) = contains i bs

write : Index n → Bool → Bits n → Bits n
write first v (_ ∷ bs) = v ∷ bs
write (next i) v (b ∷ bs) = b ∷ write i v bs

insert : Index n → Bits n → Bits n
insert i = write i true

record Removal (size : Nat) : Set where
  constructor removed
  field
    wasPresent : Bool
    remaining : Bits size

remove : Index n → Bits n → Removal n
remove i bs = removed (contains i bs) (write i false bs)

clear : ∀ n → Bits n
clear zero = empty
clear (suc n) = false ∷ clear n

isEmpty : Bits n → Bool
isEmpty empty = true
isEmpty (true ∷ _) = false
isEmpty (false ∷ bs) = isEmpty bs

checkedIndex : ∀ n → Nat → Maybe (Index n)
checkedIndex zero _ = nothing
checkedIndex (suc n) zero = just first
checkedIndex (suc n) (suc k) with checkedIndex n k
... | nothing = nothing
... | just i = just (next i)

outside-capacity : ∀ n extra → checkedIndex n (n + extra) ≡ nothing
outside-capacity zero _ = refl
outside-capacity (suc n) extra rewrite outside-capacity n extra = refl

write-at-index : ∀ (i : Index n) v bs → contains i (write i v bs) ≡ v
write-at-index first v (b ∷ bs) = refl
write-at-index (next i) v (b ∷ bs) = write-at-index i v bs

-- A write leaves the membership of every distinct index intact.
data Distinct : {size : Nat} → Index size → Index size → Set where
  before : ∀ {j : Index n} → Distinct first (next j)
  after : ∀ {i : Index n} → Distinct (next i) first
  deeper : ∀ {i j : Index n} → Distinct i j → Distinct (next i) (next j)

write-at-other : ∀ {i j : Index n} → Distinct i j → ∀ v bs →
  contains j (write i v bs) ≡ contains j bs
write-at-other before v (b ∷ bs) = refl
write-at-other after v (b ∷ bs) = refl
write-at-other (deeper d) v (b ∷ bs) = write-at-other d v bs

insert-present : ∀ (i : Index n) bs → contains i (insert i bs) ≡ true
insert-present i bs = write-at-index i true bs

remove-absent : ∀ (i : Index n) bs →
  contains i (Removal.remaining (remove i bs)) ≡ false
remove-absent i bs = write-at-index i false bs

remove-reports-previous : ∀ (i : Index n) bs →
  Removal.wasPresent (remove i bs) ≡ contains i bs
remove-reports-previous i bs = refl

clear-absent : ∀ (i : Index n) → contains i (clear n) ≡ false
clear-absent first = refl
clear-absent (next i) = clear-absent i

clear-empty : ∀ n → isEmpty (clear n) ≡ true
clear-empty zero = refl
clear-empty (suc n) = clear-empty n

empty-absent : ∀ (i : Index n) bs → isEmpty bs ≡ true → contains i bs ≡ false
empty-absent first (true ∷ _) ()
empty-absent first (false ∷ _) p = refl
empty-absent (next i) (true ∷ _) ()
empty-absent (next i) (false ∷ bs) p = empty-absent i bs p

------------------------------------------------------------------------
-- Word layout of large sets

-- A set above 64 bits stores ((capacity - 1) lsr 6) + 1 native words and
-- reads lane `index` with an unchecked 8-byte load at (index lsr 6) lsl 3
-- under the mask 1 lsl (index land 63). The model writes an index as
-- bit + word * 64 with bit < 64, which is what `lsr 6` and `land 63`
-- compute for a nonnegative index, and proves that every index below the
-- capacity loads a word inside the buffer and that distinct indices use
-- distinct (word, bit) lanes. It does not model the 64-bit operations.

open import Agda.Builtin.Nat using (_*_)

infix 4 _≤_ _<_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {m} → zero ≤ m
  s≤s : ∀ {l m} → l ≤ m → suc l ≤ suc m

_<_ : Nat → Nat → Set
l < m = suc l ≤ m

data ⊥ : Set where

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

≤-refl : ∀ m → m ≤ m
≤-refl zero = z≤n
≤-refl (suc m) = s≤s (≤-refl m)

≤-trans : ∀ {l m o} → l ≤ m → m ≤ o → l ≤ o
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

≡-≤ : ∀ {l m} → l ≡ m → l ≤ m
≡-≤ {l} refl = ≤-refl l

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : ∀ l m → l + suc m ≡ suc (l + m)
+-suc zero m = refl
+-suc (suc l) m = cong suc (+-suc l m)

+-comm : ∀ l m → l + m ≡ m + l
+-comm zero m = sym (+-zero m)
+-comm (suc l) m = trans (cong suc (+-comm l m)) (sym (+-suc m l))

+-cancel : ∀ k {a b} → k + a ≡ k + b → a ≡ b
+-cancel zero equal = equal
+-cancel (suc k) equal = +-cancel k (suc-injective equal)
  where
  suc-injective : ∀ {l m} → suc l ≡ suc m → l ≡ m
  suc-injective refl = refl

+-monoʳ : ∀ k {l m} → l ≤ m → k + l ≤ k + m
+-monoʳ zero below = below
+-monoʳ (suc k) below = s≤s (+-monoʳ k below)

≤-+ʳ : ∀ l m → l ≤ l + m
≤-+ʳ zero m = z≤n
≤-+ʳ (suc l) m = s≤s (≤-+ʳ l m)

≤-cancel : ∀ k {a b} → k + a ≤ k + b → a ≤ b
≤-cancel zero below = below
≤-cancel (suc k) (s≤s below) = ≤-cancel k below

interchange : ∀ d k m → d + (k + m) ≡ k + (d + m)
interchange zero k m = refl
interchange (suc d) k m =
  trans (cong suc (interchange d k m)) (sym (+-suc k (d + m)))

-- A low digit below the base never reaches the base.
below-base : ∀ {a k} m → a < k → k + m ≤ a → ⊥
below-base {suc a} {suc k} m (s≤s below) (s≤s above) = below-base m below above

-- An index below the capacity lies in a word below the word count.
word-bounded : ∀ k {bit bit′} word word′ → bit < k → bit′ < k →
  bit + word * k ≤ bit′ + word′ * k → word ≤ word′
word-bounded k zero word′ low low′ below = z≤n
word-bounded k {bit} {bit′} (suc word) zero low low′ below with
  below-base (bit + word * k) low′
    (≤-trans (≡-≤ (sym (interchange bit k (word * k))))
      (≤-trans below (≡-≤ (+-zero bit′))))
... | ()
word-bounded k {bit} {bit′} (suc word) (suc word′) low low′ below =
  s≤s (word-bounded k word word′ low low′
    (≤-cancel k (≤-trans (≡-≤ (sym (interchange bit k (word * k))))
      (≤-trans below (≡-≤ (interchange bit′ k (word′ * k)))))))

-- The load at byte offset word * 8 reads eight bytes inside a buffer of
-- (last-word + 1) * 8 bytes, where capacity - 1 = last-bit + last-word * 64.
load-inside : ∀ {bit last-bit} word last-word → bit < 64 → last-bit < 64 →
  bit + word * 64 ≤ last-bit + last-word * 64 →
  word * 8 + 8 ≤ suc last-word * 8
load-inside word last-word low last-low below =
  ≤-trans (≡-≤ (+-comm (word * 8) 8))
    (+-monoʳ 8 (times-eight (word-bounded 64 word last-word low last-low below)))
  where
  times-eight : ∀ {l m} → l ≤ m → l * 8 ≤ m * 8
  times-eight z≤n = z≤n
  times-eight (s≤s below) = +-monoʳ 8 (times-eight below)

-- Distinct (word, bit) lanes for distinct indices: the decomposition is
-- unique, so an update through one lane never changes another index.
lanes-unique : ∀ k {bit bit′} word word′ → bit < k → bit′ < k →
  bit + word * k ≡ bit′ + word′ * k → (bit ≡ bit′) × (word ≡ word′)
lanes-unique k {bit} {bit′} zero zero low low′ equal =
  trans (sym (+-zero bit)) (trans equal (+-zero bit′)) , refl
lanes-unique k {bit} {bit′} zero (suc word′) low low′ equal with
  below-base (bit′ + word′ * k) low
    (≡-≤ (sym (trans (sym (+-zero bit)) (trans equal (interchange bit′ k (word′ * k))))))
... | ()
lanes-unique k {bit} {bit′} (suc word) zero low low′ equal with
  below-base (bit + word * k) low′
    (≡-≤ (sym (trans (sym (+-zero bit′))
      (trans (sym equal) (interchange bit k (word * k))))))
... | ()
lanes-unique k {bit} {bit′} (suc word) (suc word′) low low′ equal
  with lanes-unique k word word′ low low′
    (+-cancel k (trans (sym (interchange bit k (word * k)))
      (trans equal (interchange bit′ k (word′ * k)))))
... | same-bit , same-word = same-bit , cong suc same-word

------------------------------------------------------------------------
-- The word count of `create`

-- Above 64 lanes `create` allocates ((capacity - 1) lsr 6) + 1 words. With
-- capacity - 1 written as last-bit + last-word * 64, last-bit < 64, that
-- is suc last-word: the words cover every lane, and the last word holds
-- at least the last lane, so no word is wasted.
words-cover : ∀ {last-bit} last-word → last-bit < 64 →
  suc (last-bit + last-word * 64) ≤ suc last-word * 64
words-cover {last-bit} last-word low = +-mono low (≤-refl (last-word * 64))
  where
  +-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  +-mono {a} {b} {c} {d} ab cd =
    ≤-trans (+-monoˡ ab c) (+-monoʳ b cd)
    where
    +-monoˡ : ∀ {a b} → a ≤ b → ∀ c → a + c ≤ b + c
    +-monoˡ z≤n c = ≤-+ˡ c
      where
      ≤-+ˡ : ∀ c {b} → c ≤ b + c
      ≤-+ˡ c {zero} = ≤-refl c
      ≤-+ˡ c {suc b} = ≤-step (≤-+ˡ c {b})
        where
        ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
        ≤-step z≤n = z≤n
        ≤-step (s≤s p) = s≤s (≤-step p)
    +-monoˡ (s≤s p) c = s≤s (+-monoˡ p c)

words-needed : ∀ last-bit last-word →
  last-word * 64 < suc (last-bit + last-word * 64)
words-needed last-bit last-word =
  s≤s (≤-trans (≡-≤ (sym (+-zero (last-word * 64))))
    (≤-trans (≡-≤ (+-comm (last-word * 64) zero))
      (+-monoˡ′ last-bit (last-word * 64))))
  where
  +-monoˡ′ : ∀ l m → zero + m ≤ l + m
  +-monoˡ′ zero m = ≤-refl m
  +-monoˡ′ (suc l) m = ≤-trans (+-monoˡ′ l m) (≤-suc (l + m))
    where
    ≤-suc : ∀ n → n ≤ suc n
    ≤-suc zero = z≤n
    ≤-suc (suc n) = s≤s (≤-suc n)

------------------------------------------------------------------------
-- The word scan of `is_empty`

-- A large set stores its lanes followed by zero padding up to a whole
-- number of words, and `is_empty` scans word by word while each word is
-- zero. The small set compares its one word with zero, which is the same
-- scan over one word. Insertion and removal address only lanes below the
-- capacity, so the padding stays zero; `Bits` holds only those lanes.
open import Agda.Builtin.List using (List; []) renaming (_∷_ to _,-_)

infixr 5 _++_

_++_ : List Bool → List Bool → List Bool
[] ++ ys = ys
(x ,- xs) ++ ys = x ,- (xs ++ ys)

lanes : Bits n → List Bool
lanes empty = []
lanes (b ∷ bs) = b ,- lanes bs

padding : Nat → List Bool
padding zero = []
padding (suc p) = false ,- padding p

concat : List (List Bool) → List Bool
concat [] = []
concat (word ,- words) = word ++ concat words

-- `load bits offset = 0L` for one word, and the loop over words.
zero-word : List Bool → Bool
zero-word [] = true
zero-word (true ,- lanes) = false
zero-word (false ,- lanes) = zero-word lanes

-- Continue past a zero word; stop at the first nonzero one.
and : Bool → Bool → Bool
and true b = b
and false b = false

scan : List (List Bool) → Bool
scan [] = true
scan (word ,- words) = and (zero-word word) (scan words)

zero-word-++ : ∀ xs ys → zero-word (xs ++ ys) ≡ and (zero-word xs) (zero-word ys)
zero-word-++ [] ys = refl
zero-word-++ (true ,- xs) ys = refl
zero-word-++ (false ,- xs) ys = zero-word-++ xs ys

-- Scanning words is testing all their lanes, however they are cut.
scan-concat : ∀ words → scan words ≡ zero-word (concat words)
scan-concat [] = refl
scan-concat (word ,- words) =
  trans (cong (and (zero-word word)) (scan-concat words))
    (sym (zero-word-++ word (concat words)))

padding-zero : ∀ p → zero-word (padding p) ≡ true
padding-zero zero = refl
padding-zero (suc p) = padding-zero p

lanes-zero : ∀ (bs : Bits n) → zero-word (lanes bs) ≡ isEmpty bs
lanes-zero empty = refl
lanes-zero (true ∷ bs) = refl
lanes-zero (false ∷ bs) = lanes-zero bs

and-true : ∀ b → and b true ≡ b
and-true true = refl
and-true false = refl

-- Whatever the word boundaries, scanning the stored words of a set is
-- `isEmpty` of its lanes, because the padding is zero.
is-empty-words : ∀ (bs : Bits n) p words →
  concat words ≡ lanes bs ++ padding p → scan words ≡ isEmpty bs
is-empty-words bs p words stored =
  trans (scan-concat words)
    (trans (cong zero-word stored)
      (trans (zero-word-++ (lanes bs) (padding p))
        (trans (cong (and (zero-word (lanes bs))) (padding-zero p))
          (trans (and-true (zero-word (lanes bs))) (lanes-zero bs)))))

------------------------------------------------------------------------
-- The storage limit of `create`

-- `create` refuses a large set when words > Sys.max_string_length / 8 and
-- otherwise allocates words * 8 bytes. With the limit written as
-- q * 8 + r, r < 8, as division by 8 gives it, the test is exact: every
-- accepted size fits the limit, so words * 8 never exceeds it, and every
-- refused size would.
scale8 : ∀ {m n} → m ≤ n → m * 8 ≤ n * 8
scale8 z≤n = z≤n
scale8 (s≤s p) = +-monoʳ 8 (scale8 p)

storage-fits : ∀ words q r → words ≤ q → words * 8 ≤ q * 8 + r
storage-fits words q r le = ≤-trans (scale8 le) (≤-+ʳ (q * 8) r)

storage-exceeds : ∀ words q r → r < 8 → q < words → q * 8 + r < words * 8
storage-exceeds words q r low over =
  ≤-trans (≡-≤ (sym (+-suc (q * 8) r)))
    (≤-trans (+-monoʳ (q * 8) low)
      (≤-trans (≡-≤ (+-comm (q * 8) 8)) (scale8 over)))

-- On 64-bit hosts Sys.max_string_length is 2^57 - 9.
max-string-length : Nat
max-string-length = 144115188075855863

max-string-length-split : max-string-length ≡ 18014398509481982 * 8 + 7
max-string-length-split = refl
