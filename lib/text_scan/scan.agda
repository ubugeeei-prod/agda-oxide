{-# OPTIONS --safe --without-K #-}

module scan where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A search returns the position of the first occurrence of a byte, or the
-- length of the text when there is none. Bytes are numbers here.

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List ℕ → ℕ
length [] = 0
length (b ∷ bs) = suc (length bs)

-- Is the needle among the bytes?
infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
n ∈ᵇ [] = false
n ∈ᵇ (b ∷ bs) with b == n
... | true = true
... | false = n ∈ᵇ bs

-- The scalar search: one byte at a time.
find : ℕ → List ℕ → ℕ
find n [] = 0
find n (b ∷ bs) with b == n
... | true = 0
... | false = suc (find n bs)

------------------------------------------------------------------------
-- What the scalar search returns

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- The result never leaves the text.
find-≤ : ∀ n bs → find n bs ≤ length bs
find-≤ n [] = z≤n
find-≤ n (b ∷ bs) with b == n
... | true = z≤n
... | false = s≤s (find-≤ n bs)

-- Bytes without the needle are passed over …
find-skip : ∀ n pre rest → (n ∈ᵇ pre) ≡ false →
  find n (pre ++ rest) ≡ length pre + find n rest
find-skip n [] rest absent = refl
find-skip n (b ∷ pre) rest absent with b == n
find-skip n (b ∷ pre) rest () | true
... | false rewrite find-skip n pre rest absent = refl

-- … so a text without it is searched to its end …
+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) rewrite +-identityʳ n = refl

++-identityʳ : ∀ bs → bs ++ [] ≡ bs
++-identityʳ [] = refl
++-identityʳ (b ∷ bs) rewrite ++-identityʳ bs = refl

find-miss : ∀ n bs → (n ∈ᵇ bs) ≡ false → find n bs ≡ length bs
find-miss n bs absent with find-skip n bs [] absent
... | skipped rewrite ++-identityʳ bs | +-identityʳ (length bs) = skipped

-- … and the first occurrence is reported exactly, whatever follows it.
find-first : ∀ n pre post → (n ∈ᵇ pre) ≡ false →
  find n (pre ++ n ∷ post) ≡ length pre
find-first n pre post absent
  rewrite find-skip n pre (n ∷ post) absent | ==-refl n = +-identityʳ (length pre)

-- Search for either byte, refining candidates in their original byte order.
find-either : ℕ → ℕ → List ℕ → ℕ
find-either n m [] = 0
find-either n m (b ∷ bs) with b == n | b == m
... | true | _ = 0
... | false | true = 0
... | false | false = suc (find-either n m bs)

-- A word can be skipped when both tests establish absence.
find-either-skip : ∀ n m pre rest →
  (n ∈ᵇ pre) ≡ false → (m ∈ᵇ pre) ≡ false →
  find-either n m (pre ++ rest) ≡ length pre + find-either n m rest
find-either-skip n m [] rest absent-n absent-m = refl
find-either-skip n m (b ∷ pre) rest absent-n absent-m with b == n | b == m
find-either-skip n m (b ∷ pre) rest () absent-m | true | _
find-either-skip n m (b ∷ pre) rest absent-n () | false | true
... | false | false rewrite find-either-skip n m pre rest absent-n absent-m = refl

min : ℕ → ℕ → ℕ
min zero _ = 0
min (suc a) zero = 0
min (suc a) (suc b) = suc (min a b)

find-either-min : ∀ n m bs → find-either n m bs ≡ min (find n bs) (find m bs)
find-either-min n m [] = refl
find-either-min n m (b ∷ bs) with b == n | b == m
... | true | _ = refl
... | false | true = refl
... | false | false rewrite find-either-min n m bs = refl

------------------------------------------------------------------------
-- Searching a block at a time

concat : List (List ℕ) → List ℕ
concat [] = []
concat (block ∷ blocks) = block ++ concat blocks

-- A block test answers for a whole block at once. It may report a candidate
-- where there is none, but when it reports none the needle is not there.
-- Eight byte lanes in a machine word, or sixteen in a vector register, are
-- such tests; nothing below depends on the size of a block.
Sound : (ℕ → List ℕ → Bool) → Set
Sound test = ∀ n block → test n block ≡ false → (n ∈ᵇ block) ≡ false

-- Skip the blocks the test clears; finish with the scalar search from the
-- first block it does not clear, or in the tail that is shorter than a block.
blockwise : (ℕ → List ℕ → Bool) → ℕ → List (List ℕ) → List ℕ → ℕ
blockwise test n [] tail = find n tail
blockwise test n (block ∷ blocks) tail with test n block
... | false = length block + blockwise test n blocks tail
... | true = find n (block ++ (concat blocks ++ tail))

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- The blockwise search returns what the scalar search returns, for every
-- sound test and every way of cutting the text into blocks. A false
-- candidate costs time, never correctness.
blockwise-find : ∀ test → Sound test → ∀ n blocks tail →
  blockwise test n blocks tail ≡ find n (concat blocks ++ tail)
blockwise-find test sound n [] tail = refl
blockwise-find test sound n (block ∷ blocks) tail
  rewrite ++-assoc block (concat blocks) tail
  with test n block in cleared
... | true = refl
... | false
  rewrite find-skip n block (concat blocks ++ tail) (sound n block cleared)
        | blockwise-find test sound n blocks tail = refl

blockwise-either : (ℕ → List ℕ → Bool) → ℕ → ℕ → List (List ℕ) → List ℕ → ℕ
blockwise-either test n m [] tail = find-either n m tail
blockwise-either test n m (block ∷ blocks) tail with test n block | test m block
... | true | _ = find-either n m (block ++ (concat blocks ++ tail))
... | false | true = find-either n m (block ++ (concat blocks ++ tail))
... | false | false = length block + blockwise-either test n m blocks tail

-- Both word tests must clear a block before it can be skipped.
blockwise-either-find : ∀ test → Sound test → ∀ n m blocks tail →
  blockwise-either test n m blocks tail ≡ find-either n m (concat blocks ++ tail)
blockwise-either-find test sound n m [] tail = refl
blockwise-either-find test sound n m (block ∷ blocks) tail
  rewrite ++-assoc block (concat blocks) tail
  with test n block in first | test m block in second
... | true | _ = refl
... | false | true = refl
... | false | false
  rewrite find-either-skip n m block (concat blocks ++ tail)
            (sound n block first) (sound m block second)
        | blockwise-either-find test sound n m blocks tail = refl

-- The test that always reports a candidate is sound, and with it the
-- blockwise search is the scalar one.
always : ℕ → List ℕ → Bool
always n block = true

always-sound : Sound always
always-sound n block ()

------------------------------------------------------------------------
-- The zero-lane word test

-- `contains_byte` computes d = word lxor repeated, then
-- (d - 0x0101…01) land (lnot d) land 0x8080…80 and reports a candidate when
-- the result is nonzero. The model reads a word as its byte lanes from the
-- least significant one. The lane difference δ stands for `lxor` and needs
-- only δ n n ≡ 0. The subtraction of one from every lane is modelled with
-- the borrow passed from lane to lane, and a lane is marked when the high
-- bit of its subtraction result and of lnot d are both set.
--
-- Not proved here: that 64-bit two's-complement subtraction equals the
-- lane-wise subtraction with borrows below, that `land 0x80` reads the
-- high bit of each lane, and that `lxor` satisfies δ n n ≡ 0. The executable
-- cases compare the word search with the scalar search over every byte
-- value, lane, and range.

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)

-- Subtract one plus the incoming borrow from every lane below 256.
subtract : Bool → List ℕ → List ℕ
subtract borrow [] = []
subtract false (zero ∷ lanes) = 255 ∷ subtract true lanes
subtract false (suc lane ∷ lanes) = lane ∷ subtract false lanes
subtract true (zero ∷ lanes) = 254 ∷ subtract true lanes
subtract true (suc zero ∷ lanes) = 255 ∷ subtract true lanes
subtract true (suc (suc lane) ∷ lanes) = lane ∷ subtract false lanes

_∧_ : Bool → Bool → Bool
true ∧ right = right
false ∧ right = false

_∨_ : Bool → Bool → Bool
true ∨ right = true
false ∨ right = right

-- The high bit of the subtracted lane and of the complemented difference.
markers : List ℕ → List ℕ → List Bool
markers (low ∷ lows) (difference ∷ differences) =
  ((127 <ᵇ low) ∧ (difference <ᵇ 128)) ∷ markers lows differences
markers lows differences = []

any : List Bool → Bool
any [] = false
any (marker ∷ rest) = marker ∨ any rest

map : (ℕ → ℕ) → List ℕ → List ℕ
map f [] = []
map f (b ∷ bs) = f b ∷ map f bs

word-test : (ℕ → ℕ → ℕ) → ℕ → List ℕ → Bool
word-test δ n block = any (markers (subtract false lanes) lanes)
  where
  lanes = map (δ n) block

∨-right : ∀ left {right} → right ≡ true → (left ∨ right) ≡ true
∨-right true equal = refl
∨-right false equal = equal

-- No borrow reaches the lowest zero lane, so its marker is set.
zero-lane-marked : ∀ lanes → (0 ∈ᵇ lanes) ≡ true →
  any (markers (subtract false lanes) lanes) ≡ true
zero-lane-marked (zero ∷ lanes) found = refl
zero-lane-marked (suc lane ∷ lanes) found =
  ∨-right _ (zero-lane-marked lanes found)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero equal = refl
==-sound (suc m) (suc n) equal with ==-sound m n equal
... | refl = refl

-- A lane equal to the needle has a zero difference.
needle-zero-lane : ∀ (δ : ℕ → ℕ → ℕ) → (∀ n → δ n n ≡ 0) → ∀ n block →
  (n ∈ᵇ block) ≡ true → (0 ∈ᵇ map (δ n) block) ≡ true
needle-zero-lane δ self n (b ∷ block) found with b == n in same
... | true rewrite ==-sound b n same | self n = refl
... | false with δ n b == 0
...   | true = refl
...   | false = needle-zero-lane δ self n block found

data ⊥ : Set where

true≢false : true ≡ false → ⊥
true≢false ()

sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {x y z : Bool} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

-- The word test is a sound block test for every lane difference that
-- vanishes on equal bytes.
word-test-sound : ∀ (δ : ℕ → ℕ → ℕ) → (∀ n → δ n n ≡ 0) → Sound (word-test δ)
word-test-sound δ self n block cleared with n ∈ᵇ block in found
... | false = refl
... | true with () ← true≢false (trans
  (sym (zero-lane-marked (map (δ n) block)
    (needle-zero-lane δ self n block found))) cleared)

-- So the word search returns the scalar result for any cut into blocks.
word-find : ∀ (δ : ℕ → ℕ → ℕ) → (∀ n → δ n n ≡ 0) → ∀ n blocks tail →
  blockwise (word-test δ) n blocks tail ≡ find n (concat blocks ++ tail)
word-find δ self = blockwise-find (word-test δ) (word-test-sound δ self)

-- A one lane above a zero lane is a false candidate: the borrow marks it.
_ : markers (subtract false (0 ∷ 1 ∷ [])) (0 ∷ 1 ∷ []) ≡ true ∷ true ∷ []
_ = refl

-- A printable run is a prefix whose bytes all pass the ASCII and delimiter
-- predicate. Use the same model for any choice of delimiters.
prefix : (ℕ → Bool) → List ℕ → ℕ
prefix plain [] = 0
prefix plain (byte ∷ rest) with plain byte
... | false = 0
... | true = suc (prefix plain rest)

prefix-bounded : ∀ plain bytes → prefix plain bytes ≤ length bytes
prefix-bounded plain [] = z≤n
prefix-bounded plain (byte ∷ rest) with plain byte
... | false = z≤n
... | true = s≤s (prefix-bounded plain rest)

prefix-stops : ∀ plain byte rest → plain byte ≡ false → prefix plain (byte ∷ rest) ≡ 0
prefix-stops plain byte rest rejected rewrite rejected = refl

all-plain : (ℕ → Bool) → List ℕ → Bool
all-plain plain [] = true
all-plain plain (byte ∷ rest) with plain byte
... | false = false
... | true = all-plain plain rest

prefix-skip : ∀ plain block tail → all-plain plain block ≡ true →
  prefix plain (block ++ tail) ≡ length block + prefix plain tail
prefix-skip plain [] tail admitted = refl
prefix-skip plain (byte ∷ block) tail admitted with plain byte
... | false with admitted
...   | ()
prefix-skip plain (byte ∷ block) tail admitted | true
  rewrite prefix-skip plain block tail admitted = refl

-- A conservative word predicate may stop at a harmless candidate. Refining
-- from that byte range returns the same prefix as the scalar search.
Clear : (ℕ → Bool) → (List ℕ → Bool) → Set
Clear plain safe = ∀ block → safe block ≡ true → all-plain plain block ≡ true

prefix-blocks : (ℕ → Bool) → (List ℕ → Bool) → List (List ℕ) → List ℕ → ℕ
prefix-blocks plain safe [] tail = prefix plain tail
prefix-blocks plain safe (block ∷ blocks) tail with safe block
... | false = prefix plain (block ++ (concat blocks ++ tail))
... | true = length block + prefix-blocks plain safe blocks tail

prefix-blocks-correct : ∀ plain safe → Clear plain safe → ∀ blocks tail →
  prefix-blocks plain safe blocks tail ≡ prefix plain (concat blocks ++ tail)
prefix-blocks-correct plain safe clear [] tail = refl
prefix-blocks-correct plain safe clear (block ∷ blocks) tail
  rewrite ++-assoc block (concat blocks) tail
  with safe block in admitted
... | false = refl
... | true
  rewrite prefix-skip plain block (concat blocks ++ tail) (clear block admitted)
        | prefix-blocks-correct plain safe clear blocks tail = refl

-- The DEL mask tests the original high bit together with the high bit after
-- adding one. Model a lane's low bits in carry order, least significant first.
carry-into-high : List Bool → Bool
carry-into-high [] = true
carry-into-high (false ∷ _) = false
carry-into-high (true ∷ low) = carry-into-high low

high-after-increment : Bool → List Bool → Bool
high-after-increment false low = carry-into-high low
high-after-increment true low with carry-into-high low
... | false = true
... | true = false

carry-out : Bool → List Bool → Bool
carry-out false low = false
carry-out true low = carry-into-high low

marked-high : Bool → List Bool → Bool
marked-high false low = high-after-increment false low
marked-high true low = true

-- For seven low bits, carry into the high bit singles out DEL. At the first
-- marked lane, no preceding ASCII lane can have supplied an outgoing carry.
mark-ascii : ∀ low → marked-high false low ≡ carry-into-high low
mark-ascii low = refl

mark-non-ascii : ∀ low → marked-high true low ≡ true
mark-non-ascii low = refl

ascii-stops-carry : ∀ low → carry-out false low ≡ false
ascii-stops-carry low = refl

------------------------------------------------------------------------
-- Searching for a fragment

prefix? : List ℕ → List ℕ → Bool
prefix? [] bs = true
prefix? (n ∷ ns) [] = false
prefix? (n ∷ ns) (b ∷ bs) with b == n
... | true = prefix? ns bs
... | false = false

occurs? : List ℕ → List ℕ → Bool
occurs? ns [] = prefix? ns []
occurs? ns (b ∷ bs) with prefix? ns (b ∷ bs)
... | true = true
... | false = occurs? ns bs

prefix-self : ∀ ns rest → prefix? ns (ns ++ rest) ≡ true
prefix-self [] rest = refl
prefix-self (n ∷ ns) rest rewrite ==-refl n = prefix-self ns rest

occurs-here : ∀ ns bs → prefix? ns bs ≡ true → occurs? ns bs ≡ true
occurs-here ns [] here = here
occurs-here ns (b ∷ bs) here rewrite here = refl

occurs-later : ∀ ns b bs → occurs? ns bs ≡ true → occurs? ns (b ∷ bs) ≡ true
occurs-later ns b bs later with prefix? ns (b ∷ bs)
... | true = refl
... | false = later

-- Every occurrence is found, whatever surrounds it.
occurs-found : ∀ pre ns rest → occurs? ns (pre ++ (ns ++ rest)) ≡ true
occurs-found [] ns rest = occurs-here ns (ns ++ rest) (prefix-self ns rest)
occurs-found (b ∷ pre) ns rest =
  occurs-later ns b (pre ++ (ns ++ rest)) (occurs-found pre ns rest)

-- A position whose byte is not the fragment's first can be skipped.
occurs-skip : ∀ n ns b bs → (b == n) ≡ false →
  occurs? (n ∷ ns) (b ∷ bs) ≡ occurs? (n ∷ ns) bs
occurs-skip n ns b bs differs rewrite differs = refl
