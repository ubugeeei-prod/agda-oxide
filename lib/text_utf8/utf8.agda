{-# OPTIONS --safe --without-K #-}

module utf8 where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The decoder reads a leading byte and the continuation bytes it announces.
-- The model keeps of a byte only its class, not its payload bits. The last
-- section adds payloads to show that accepted sequences are canonical.

data Byte : Set where
  ascii : Byte -- 0xxxxxxx, a scalar by itself
  lead : ℕ → Byte -- announces suc n continuation bytes (n is 0, 1, or 2 in UTF-8)
  cont : Byte -- 10xxxxxx, continues a scalar
  bad : Byte -- a byte no encoding contains

-- Decoding at a position gives a scalar that occupies further bytes, or
-- reports the byte as malformed (scalar -1 in the implementation).
data Decoded : Set where
  scalar : (extra : ℕ) → Decoded
  malformed : Decoded

private
  variable
    A B : Set

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

replicate : ℕ → A → List A
replicate zero x = []
replicate (suc n) x = x ∷ replicate n x

map : (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

------------------------------------------------------------------------
-- Decoding one scalar

-- Does the input start with n continuation bytes? The end of the input is
-- tested before each byte is read.
continues : ℕ → List Byte → Bool
continues zero bs = true
continues (suc n) (cont ∷ bs) = continues n bs
continues (suc n) _ = false

decode : Byte → List Byte → Decoded
decode ascii rest = scalar 0
decode (lead n) rest with continues (suc n) rest
... | true = scalar (suc n)
... | false = malformed
decode cont rest = malformed
decode bad rest = malformed

-- Bytes consumed after the first one; recovery consumes none.
extra : Decoded → ℕ
extra (scalar n) = n
extra malformed = 0

width : Decoded → ℕ
width d = suc (extra d)

-- Progress: every decode consumes at least one byte, so loops over an input
-- terminate, and recovery consumes exactly one, so no byte is swallowed.
width-positive : ∀ d → 1 ≤ width d
width-positive d = s≤s z≤n

recovery-width : width malformed ≡ 1
recovery-width = refl

continues-length : ∀ n bs → continues n bs ≡ true → n ≤ length bs
continues-length zero bs p = z≤n
continues-length (suc n) (cont ∷ bs) p = s≤s (continues-length n bs p)
continues-length (suc n) [] ()
continues-length (suc n) (ascii ∷ bs) ()
continues-length (suc n) (lead _ ∷ bs) ()
continues-length (suc n) (bad ∷ bs) ()

-- Bounds: a decode never consumes bytes beyond the end of the input.
decode-bounded : ∀ b rest → extra (decode b rest) ≤ length rest
decode-bounded ascii rest = z≤n
decode-bounded cont rest = z≤n
decode-bounded bad rest = z≤n
decode-bounded (lead n) rest with continues (suc n) rest in eq
... | true = continues-length (suc n) rest eq
... | false = z≤n

-- At a byte budget, an empty continuation prefix remains undecided. A prefix
-- with a decided continuation result agrees with its extension by any bytes.
prefix-continues : ℕ → List Byte → Maybe Bool
prefix-continues zero bs = just true
prefix-continues (suc n) [] = nothing
prefix-continues (suc n) (cont ∷ bs) = prefix-continues n bs
prefix-continues (suc n) (ascii ∷ bs) = just false
prefix-continues (suc n) (lead _ ∷ bs) = just false
prefix-continues (suc n) (bad ∷ bs) = just false

prefix-continues-agrees : ∀ n bs suffix result →
  prefix-continues n bs ≡ just result → continues n (bs ++ suffix) ≡ result
prefix-continues-agrees zero bs suffix .true refl = refl
prefix-continues-agrees (suc n) [] suffix result ()
prefix-continues-agrees (suc n) (cont ∷ bs) suffix result decided =
  prefix-continues-agrees n bs suffix result decided
prefix-continues-agrees (suc n) (ascii ∷ bs) suffix .false refl = refl
prefix-continues-agrees (suc n) (lead m ∷ bs) suffix .false refl = refl
prefix-continues-agrees (suc n) (bad ∷ bs) suffix .false refl = refl

------------------------------------------------------------------------
-- Scanning a whole input

-- The loop of `valid` and of every client: decode at a position, then move
-- past the bytes that decode consumed. `skip` counts bytes still to pass.
scan : ℕ → List Byte → List Decoded
scan skip [] = []
scan (suc skip) (b ∷ bs) = scan skip bs
scan zero (b ∷ bs) = decode b bs ∷ scan (extra (decode b bs)) bs

total : List Decoded → ℕ
total [] = 0
total (d ∷ ds) = width d + total ds

-- The decoded widths tile the input: each byte, well formed or not, belongs
-- to exactly one result.
scan-tiles : ∀ skip bs → skip ≤ length bs → skip + total (scan skip bs) ≡ length bs
scan-tiles zero [] p = refl
scan-tiles (suc skip) [] ()
scan-tiles (suc skip) (b ∷ bs) (s≤s p) rewrite scan-tiles skip bs p = refl
scan-tiles zero (b ∷ bs) p
  rewrite scan-tiles (extra (decode b bs)) bs (decode-bounded b bs) = refl

scan-covers : ∀ bs → total (scan 0 bs) ≡ length bs
scan-covers bs = scan-tiles 0 bs z≤n

------------------------------------------------------------------------
-- Skipping a complete word of ASCII

ascii-prefix : ℕ → List Byte → Bool
ascii-prefix zero bs = true
ascii-prefix (suc n) (ascii ∷ bs) = ascii-prefix n bs
ascii-prefix (suc n) _ = false

drop : ℕ → List A → List A
drop zero bs = bs
drop (suc n) [] = []
drop (suc n) (_ ∷ bs) = drop n bs

ascii-prefix-bounded : ∀ n bs → ascii-prefix n bs ≡ true → n ≤ length bs
ascii-prefix-bounded zero bs p = z≤n
ascii-prefix-bounded (suc n) [] ()
ascii-prefix-bounded (suc n) (ascii ∷ bs) p = s≤s (ascii-prefix-bounded n bs p)
ascii-prefix-bounded (suc n) (lead _ ∷ bs) ()
ascii-prefix-bounded (suc n) (cont ∷ bs) ()
ascii-prefix-bounded (suc n) (bad ∷ bs) ()

-- Each skipped byte contributes one valid scalar. The suffix starts at the
-- identical decoder position, even when its first byte is malformed.
scan-ascii-prefix : ∀ n bs → ascii-prefix n bs ≡ true →
  scan 0 bs ≡ replicate n (scalar 0) ++ scan 0 (drop n bs)
scan-ascii-prefix zero bs p = refl
scan-ascii-prefix (suc n) [] ()
scan-ascii-prefix (suc n) (ascii ∷ bs) p rewrite scan-ascii-prefix n bs p = refl
scan-ascii-prefix (suc n) (lead _ ∷ bs) ()
scan-ascii-prefix (suc n) (cont ∷ bs) ()
scan-ascii-prefix (suc n) (bad ∷ bs) ()

------------------------------------------------------------------------
-- Decoding inverts encoding

-- A scalar with n continuation bytes.
encode : ℕ → List Byte
encode zero = ascii ∷ []
encode (suc n) = lead n ∷ replicate (suc n) cont

encodeAll : List ℕ → List Byte
encodeAll [] = []
encodeAll (n ∷ ns) = encode n ++ encodeAll ns

continues-replicate : ∀ n rest → continues n (replicate n cont ++ rest) ≡ true
continues-replicate zero rest = refl
continues-replicate (suc n) rest = continues-replicate n rest

-- An encoded scalar decodes to itself whatever follows it.
decode-encode : ∀ n rest →
  decode (lead n) (replicate (suc n) cont ++ rest) ≡ scalar (suc n)
decode-encode n rest rewrite continues-replicate n rest = refl

scan-skip : ∀ n rest → scan n (replicate n cont ++ rest) ≡ scan 0 rest
scan-skip zero rest = refl
scan-skip (suc n) rest = scan-skip n rest

-- Scanning encoded scalars returns exactly those scalars, with no recovery.
scan-encodeAll : ∀ ns → scan 0 (encodeAll ns) ≡ map scalar ns
scan-encodeAll [] = refl
scan-encodeAll (zero ∷ ns) rewrite scan-encodeAll ns = refl
scan-encodeAll (suc n ∷ ns)
  rewrite continues-replicate n (encodeAll ns)
        | scan-skip n (encodeAll ns)
        | scan-encodeAll ns = refl

------------------------------------------------------------------------
-- Truncation is recovered bytewise

continues-short : ∀ k j → continues (suc (k + j)) (replicate k cont) ≡ false
continues-short zero j = refl
continues-short (suc k) j = continues-short k j

-- A sequence that ends before its last continuation byte is malformed.
decode-truncated : ∀ k j → decode (lead (k + j)) (replicate k cont) ≡ malformed
decode-truncated k j rewrite continues-short k j = refl

scan-continuations : ∀ k → scan 0 (replicate k cont) ≡ replicate k malformed
scan-continuations zero = refl
scan-continuations (suc k) rewrite scan-continuations k = refl

-- Each of its bytes is then reported on its own, so all are preserved.
scan-truncated : ∀ k j →
  scan 0 (lead (k + j) ∷ replicate k cont) ≡ replicate (suc k) malformed
scan-truncated k j rewrite continues-short k j | scan-continuations k = refl

-- An interrupted sequence does not swallow the scalar that interrupts it.
_ : scan 0 (lead 1 ∷ cont ∷ ascii ∷ []) ≡ malformed ∷ malformed ∷ scalar 0 ∷ []
_ = refl

-- This is a model of byte classes. It does not prove that the OxCaml decoder
-- refines it, and it leaves out the payload bits: the scalar value, the
-- rejection of overlong encodings, surrogates, and values above U+10FFFF,
-- `encode_into`, and `is_space` are covered by the executable tests, which
-- compare every scalar and seeded byte sequences with the standard library.
-- The last two sections model the payloads of decoding and encoding.

------------------------------------------------------------------------
-- Accepted sequences are canonical

-- The class model above ignores payload bits. Here a sequence keeps them:
-- a lead byte is its class base plus a payload (0xc0 + a, 0xe0 + a,
-- 0xf0 + a), a continuation byte is 0x80 + b, and an ASCII byte x is the
-- pair of base-64 digits of x. `Accepted` states the range checks of
-- `decode_at` on payloads: 0xc2 ≤ first ≤ 0xdf, the 0xe0 and 0xed second
-- byte limits, 0xf0 ≤ first ≤ 0xf4 with the 0xf0 and 0xf4 limits, and
-- continuation bytes. Translating byte ranges to payload ranges is a
-- subtraction of the class base that this model does not check.

open import Agda.Builtin.Nat using (_*_)

data Sequence : Set where
  one : (high low : ℕ) → Sequence
  two : (a b : ℕ) → Sequence
  three : (a b c : ℕ) → Sequence
  four : (a b c d : ℕ) → Sequence

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data ⊥ : Set where

Not : Set → Set
Not A = A → ⊥

data Accepted : Sequence → Set where
  one : ∀ {high low} → high < 2 → low < 64 → Accepted (one high low)
  two : ∀ {a b} → 2 ≤ a → a < 32 → b < 64 → Accepted (two a b)
  three : ∀ {a b c} → a < 16 → b < 64 → c < 64 →
    (a ≡ 0 → 32 ≤ b) → (a ≡ 13 → b < 32) → Accepted (three a b c)
  four : ∀ {a b c d} → a < 5 → b < 64 → c < 64 → d < 64 →
    (a ≡ 0 → 16 ≤ b) → (a ≡ 4 → b < 16) → Accepted (four a b c d)

-- The decoded scalar as four base-64 digits, most significant first; the
-- native shifts by 18, 12, and 6 place them.
record Digits : Set where
  constructor digits
  field
    d₃ d₂ d₁ d₀ : ℕ

scalar-digits : Sequence → Digits
scalar-digits (one high low) = digits 0 0 high low
scalar-digits (two a b) = digits 0 0 a b
scalar-digits (three a b c) = digits 0 a b c
scalar-digits (four a b c d) = digits a b c d

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

≤-irrefl : ∀ {n} → suc n ≤ n → ⊥
≤-irrefl (s≤s below) = ≤-irrefl below

-- A payload cannot be both below and at least a bound.
apart : ∀ {n bound} → n < bound → bound ≤ n → ⊥
apart below above = ≤-irrefl (≤-trans below above)

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

no-zero : ∀ {n} → suc n ≤ 0 → ⊥
no-zero ()

two≤32 : 2 ≤ 32
two≤32 = s≤s (s≤s z≤n)

-- Equal decoded digits come from the same accepted sequence: each width
-- covers digit patterns the other widths exclude, so no scalar has an
-- overlong or second encoding.
canonical : ∀ {s t} → Accepted s → Accepted t →
  scalar-digits s ≡ scalar-digits t → s ≡ t
canonical (one _ _) (one _ _) refl = refl
canonical (two _ _ _) (two _ _ _) refl = refl
canonical (three _ _ _ _ _) (three _ _ _ _ _) refl = refl
canonical (four _ _ _ _ _ _) (four _ _ _ _ _ _) refl = refl
canonical (one high _) (two least _ _) refl = ⊥-elim (apart high least)
canonical (two least _ _) (one high _) refl = ⊥-elim (apart high least)
canonical (one high _) (three _ _ _ e0 _) refl =
  ⊥-elim (apart (≤-trans high two≤32) (e0 refl))
canonical (three _ _ _ e0 _) (one high _) refl =
  ⊥-elim (apart (≤-trans high two≤32) (e0 refl))
canonical (one _ _) (four _ _ _ _ f0 _) refl = ⊥-elim (no-zero (f0 refl))
canonical (four _ _ _ _ f0 _) (one _ _) refl = ⊥-elim (no-zero (f0 refl))
canonical (two _ below _) (three _ _ _ e0 _) refl =
  ⊥-elim (apart below (e0 refl))
canonical (three _ _ _ e0 _) (two _ below _) refl =
  ⊥-elim (apart below (e0 refl))
canonical (two _ _ _) (four _ _ _ _ f0 _) refl = ⊥-elim (no-zero (f0 refl))
canonical (four _ _ _ _ f0 _) (two _ _ _) refl = ⊥-elim (no-zero (f0 refl))
canonical (three below _ _ _ _) (four _ _ _ _ f0 _) refl =
  ⊥-elim (apart below (f0 refl))
canonical (four _ _ _ _ f0 _) (three below _ _ _ _) refl =
  ⊥-elim (apart below (f0 refl))

-- No accepted sequence decodes to a surrogate, U+D800 to U+DFFF, whose
-- digits are 0, 13, and at least 32.
data Surrogate : Digits → Set where
  surrogate : ∀ {d₁ d₀} → 32 ≤ d₁ → Surrogate (digits 0 13 d₁ d₀)

no-surrogate : ∀ {s} → Accepted s → Surrogate (scalar-digits s) → ⊥
no-surrogate (three _ _ _ _ ed) (surrogate least) = apart (ed refl) least
no-surrogate (four _ _ _ _ f0 _) (surrogate least) =
  apart (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s
    (s≤s (s≤s z≤n)))))))))))))) (f0 refl)

-- The scalar value of the digits; with the three low digits below 64 the
-- value determines them.
value : Digits → ℕ
value (digits d₃ d₂ d₁ d₀) = d₀ + (d₁ + (d₂ + d₃ * 64) * 64) * 64

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-cancel : ∀ k {a b} → k + a ≡ k + b → a ≡ b
+-cancel zero equal = equal
+-cancel (suc k) equal = +-cancel k (suc-injective equal)
  where
  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

interchange : ∀ d k m → d + (k + m) ≡ k + (d + m)
interchange zero k m = refl
interchange (suc d) k m =
  trans (cong suc (interchange d k m)) (sym (+-suc k (d + m)))

below-base : ∀ {a k} m → a < k → a ≡ k + m → ⊥
below-base {k = suc k} m (s≤s fits) refl = escape m fits
  where
  escape : ∀ {k} m → suc (k + m) ≤ k → ⊥
  escape {suc k} m (s≤s fits) = escape m fits

-- Unique base-k decomposition with a low digit below k.
base : ∀ k {d d′} x y → d < k → d′ < k →
  d + x * k ≡ d′ + y * k → (d ≡ d′) × (x ≡ y)
base k {d} {d′} zero zero low low′ equal =
  trans (sym (+-zero d)) (trans equal (+-zero d′)) , refl
base k {d} {d′} zero (suc y) low low′ equal = ⊥-elim (below-base (d′ + y * k) low
  (trans (sym (+-zero d)) (trans equal (interchange d′ k (y * k)))))
base k {d} {d′} (suc x) zero low low′ equal = ⊥-elim (below-base (d + x * k) low′
  (trans (sym (+-zero d′)) (trans (sym equal) (interchange d k (x * k)))))
base k {d} {d′} (suc x) (suc y) low low′ equal
  with base k x y low low′
         (+-cancel k (trans (sym (interchange d k (x * k)))
           (trans equal (interchange d′ k (y * k)))))
... | same-digit , same-high = same-digit , cong suc same-high

-- The three low digits of every accepted sequence are below 64.
data Low : Digits → Set where
  low : ∀ {d₃ d₂ d₁ d₀} → d₂ < 64 → d₁ < 64 → d₀ < 64 →
    Low (digits d₃ d₂ d₁ d₀)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s below) = s≤s (≤-step below)

<64 : ∀ {n bound} → n < bound → bound ≤ 64 → n < 64
<64 below fits = ≤-trans below fits

zero<64 : 0 < 64
zero<64 = s≤s z≤n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-+ : ∀ m n → m ≤ n + m
≤-+ m zero = ≤-refl m
≤-+ m (suc n) = ≤-step (≤-+ m n)

accepted-low : ∀ {s} → Accepted s → Low (scalar-digits s)
accepted-low (one high below) =
  low zero<64 (≤-trans high (≤-+ 2 62)) below
accepted-low (two _ below below′) = low zero<64 (≤-trans below (≤-+ 32 32)) below′
accepted-low (three below b c _ _) = low (≤-trans below (≤-+ 16 48)) b c
accepted-low (four _ b c d _ _) = low b c d

value-injective : ∀ {x y} → Low x → Low y → value x ≡ value y → x ≡ y
value-injective {digits d₃ d₂ d₁ d₀} {digits e₃ e₂ e₁ e₀}
  (low p₂ p₁ p₀) (low q₂ q₁ q₀) equal
  with base 64 (d₁ + (d₂ + d₃ * 64) * 64) (e₁ + (e₂ + e₃ * 64) * 64)
         p₀ q₀ equal
... | refl , high with base 64 (d₂ + d₃ * 64) (e₂ + e₃ * 64) p₁ q₁ high
...   | refl , higher with base 64 d₃ e₃ p₂ q₂ higher
...     | refl , refl = refl

-- The decoder is injective on accepted sequences: equal scalars come from
-- equal byte sequences.
decode-injective : ∀ {s t} → Accepted s → Accepted t →
  value (scalar-digits s) ≡ value (scalar-digits t) → s ≡ t
decode-injective accepted accepted′ equal =
  canonical accepted accepted′
    (value-injective (accepted-low accepted) (accepted-low accepted′) equal)

------------------------------------------------------------------------
-- Encoding produces the one accepted sequence

-- `encode_into` picks a width from the scalar and writes the payloads
-- `scalar lsr 6`, `lsr 12`, or `lsr 18` into the lead byte and each lower
-- base-64 digit into a continuation byte. On the scalar's base-64 digits
-- d₃ d₂ d₁ d₀ those payloads are digits, and the width tests are digit
-- tests: `scalar < 0x80` is d₃ = d₂ = 0 and d₁ < 2, `scalar < 0x800` is
-- d₃ = d₂ = 0 and d₁ < 32, and `scalar < 0x10000` is d₃ = 0 and d₂ < 16.
-- The model below takes the digits as input and makes these digit tests;
-- the last section derives them from the scalar's comparisons. It proves that
-- every Unicode scalar (at most U+10FFFF and not a surrogate) encodes to a
-- sequence the decoder accepts, that decoding gives back its digits, and
-- with `canonical` that this is the only accepted sequence with those
-- digits. Byte values, `lor` as the addition of a class base, and the
-- output range checks are not modelled; the conformance test compares
-- `encode_into` with the standard encoder on every scalar.

open import Agda.Builtin.Nat renaming (_<_ to _<ᵇ_) using ()

-- The digits of a Unicode scalar.
data Scalar : Digits → Set where
  scalar : ∀ {d₃ d₂ d₁ d₀} → d₂ < 64 → d₁ < 64 → d₀ < 64 →
    d₃ < 5 → (d₃ ≡ 4 → d₂ < 16) → (d₃ ≡ 0 → d₂ ≡ 13 → d₁ < 32) →
    Scalar (digits d₃ d₂ d₁ d₀)

encoded : Digits → Sequence
encoded (digits zero zero d₁ d₀) with d₁ <ᵇ 2 | d₁ <ᵇ 32
... | true | _ = one d₁ d₀
... | false | true = two d₁ d₀
... | false | false = three zero d₁ d₀
encoded (digits zero (suc d₂) d₁ d₀) with suc d₂ <ᵇ 16
... | true = three (suc d₂) d₁ d₀
... | false = four zero (suc d₂) d₁ d₀
encoded (digits (suc d₃) d₂ d₁ d₀) = four (suc d₃) d₂ d₁ d₀

<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → m < n
<ᵇ-true zero (suc n) yes = s≤s z≤n
<ᵇ-true (suc m) (suc n) yes = s≤s (<ᵇ-true m n yes)

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero no = z≤n
<ᵇ-false (suc m) (suc n) no = s≤s (<ᵇ-false m n no)

zero-suc : ∀ {n} → zero ≡ suc n → ⊥
zero-suc ()

-- Every scalar encodes to an accepted sequence …
encode-accepted : ∀ {d} → Scalar d → Accepted (encoded d)
encode-accepted {digits zero zero d₁ d₀} (scalar _ b c _ _ _)
  with d₁ <ᵇ 2 in small | d₁ <ᵇ 32 in medium
... | true | _ = one (<ᵇ-true d₁ 2 small) c
... | false | true = two (<ᵇ-false d₁ 2 small) (<ᵇ-true d₁ 32 medium) c
... | false | false =
  three (s≤s z≤n) b c (λ _ → <ᵇ-false d₁ 32 medium) (λ ())
encode-accepted {digits zero (suc d₂) d₁ d₀} (scalar a b c _ _ ns)
  with suc d₂ <ᵇ 16 in small
... | true = three (<ᵇ-true (suc d₂) 16 small) b c (λ ()) (ns refl)
... | false = four (s≤s z≤n) a b c (λ _ → <ᵇ-false (suc d₂) 16 small) (λ ())
encode-accepted {digits (suc d₃) d₂ d₁ d₀} (scalar a b c top four-limit _) =
  four top a b c (λ ()) four-limit

-- … whose decoded digits are the scalar's …
encode-digits : ∀ {d} → Scalar d → scalar-digits (encoded d) ≡ d
encode-digits {digits zero zero d₁ d₀} _ with d₁ <ᵇ 2 | d₁ <ᵇ 32
... | true | _ = refl
... | false | true = refl
... | false | false = refl
encode-digits {digits zero (suc d₂) d₁ d₀} _ with suc d₂ <ᵇ 16
... | true = refl
... | false = refl
encode-digits {digits (suc d₃) d₂ d₁ d₀} _ = refl

-- … and no other accepted sequence decodes to them.
encode-unique : ∀ {d s} → Scalar d → Accepted s → scalar-digits s ≡ d → s ≡ encoded d
encode-unique valid accepted decoded =
  canonical accepted (encode-accepted valid)
    (trans decoded (sym (encode-digits valid)))

------------------------------------------------------------------------
-- The width comparisons are the digit tests

-- `encode_into` chooses its width by comparing the scalar with 0x80, 0x800,
-- and 0x10000. The section above takes the digit tests that those
-- comparisons amount to as given. Here they are derived: with the three
-- low digits below 64, comparing `value` with each bound is the digit test
-- (`below-0x80`, `below-0x800`, `below-0x10000`). So the width chosen by
-- comparisons on the scalar is the width of the sequence `encoded` gives
-- (`comparison-width`). The comparisons are Agda's builtin `<`, which
-- agrees with OCaml's `<` on these non-negative values; the proofs reason
-- about it symbolically, without evaluating numbers up to 0x10000.

open import Agda.Builtin.Nat using (_==_)

infixr 6 _and_

_and_ : Bool → Bool → Bool
true and b = b
false and _ = false

-- Adding the same amount on both sides keeps a comparison.
peel-< : ∀ n a b → ((n + a) <ᵇ (n + b)) ≡ (a <ᵇ b)
peel-< zero a b = refl
peel-< (suc n) a b = peel-< n a b

-- Raising the bound keeps a comparison that holds.
<ᵇ-grow : ∀ a b m → (a <ᵇ b) ≡ true → (a <ᵇ (b + m)) ≡ true
<ᵇ-grow zero (suc b) m _ = refl
<ᵇ-grow (suc a) (suc b) m p = <ᵇ-grow a b m p
<ᵇ-grow _ zero _ ()

-- A number at least n is not below a bound of at most n.
above-< : ∀ n m k → (k <ᵇ suc n) ≡ true → ((n + m) <ᵇ k) ≡ false
above-< zero m zero _ = refl
above-< zero m (suc k) ()
above-< (suc n) m zero _ = refl
above-< (suc n) m (suc k) p = above-< n m k p

-- d + x · 64 < k · 64 is x < k when d is a digit.
shift-< : ∀ d x k → (d <ᵇ 64) ≡ true → ((d + x * 64) <ᵇ (k * 64)) ≡ (x <ᵇ k)
shift-< d x zero _ = refl
shift-< d zero (suc k) p = trans (cong (λ n → n <ᵇ (64 + k * 64)) (+-zero d)) (<ᵇ-grow d 64 (k * 64) p)
shift-< d (suc x) (suc k) p =
  trans (cong (λ n → n <ᵇ (64 + k * 64)) (interchange d 64 (x * 64)))
    (trans (peel-< 64 (d + x * 64) (k * 64)) (shift-< d x k p))

-- d + w · 64 < k, for a bound k of at most 64, is w = 0 and d < k.
low-< : ∀ d w k → (k <ᵇ 65) ≡ true → ((d + w * 64) <ᵇ k) ≡ ((w == 0) and (d <ᵇ k))
low-< d zero k _ = cong (λ n → n <ᵇ k) (+-zero d)
low-< d (suc w) k p =
  trans (cong (λ n → n <ᵇ k) (interchange d 64 (w * 64))) (above-< 64 (d + w * 64) k p)

-- The two high digits are zero exactly when d₂ + d₃ · 64 is.
high-zero : ∀ d₂ d₃ → ((d₂ + d₃ * 64) == 0) ≡ ((d₃ == 0) and (d₂ == 0))
high-zero d₂ zero = cong (λ n → n == 0) (+-zero d₂)
high-zero d₂ (suc d₃) = cong (λ n → n == 0) (interchange d₂ 64 (d₃ * 64))

below-0x80 : ∀ d₃ d₂ d₁ d₀ → (d₁ <ᵇ 64) ≡ true → (d₀ <ᵇ 64) ≡ true →
  (value (digits d₃ d₂ d₁ d₀) <ᵇ 128) ≡ (((d₃ == 0) and (d₂ == 0)) and (d₁ <ᵇ 2))
below-0x80 d₃ d₂ d₁ d₀ p₁ p₀ =
  trans (shift-< d₀ (d₁ + (d₂ + d₃ * 64) * 64) 2 p₀)
    (trans (low-< d₁ (d₂ + d₃ * 64) 2 refl)
      (cong (λ b → b and (d₁ <ᵇ 2)) (high-zero d₂ d₃)))

below-0x800 : ∀ d₃ d₂ d₁ d₀ → (d₁ <ᵇ 64) ≡ true → (d₀ <ᵇ 64) ≡ true →
  (value (digits d₃ d₂ d₁ d₀) <ᵇ 2048) ≡ (((d₃ == 0) and (d₂ == 0)) and (d₁ <ᵇ 32))
below-0x800 d₃ d₂ d₁ d₀ p₁ p₀ =
  trans (shift-< d₀ (d₁ + (d₂ + d₃ * 64) * 64) 32 p₀)
    (trans (low-< d₁ (d₂ + d₃ * 64) 32 refl)
      (cong (λ b → b and (d₁ <ᵇ 32)) (high-zero d₂ d₃)))

below-0x10000 : ∀ d₃ d₂ d₁ d₀ → (d₁ <ᵇ 64) ≡ true → (d₀ <ᵇ 64) ≡ true →
  (value (digits d₃ d₂ d₁ d₀) <ᵇ 65536) ≡ ((d₃ == 0) and (d₂ <ᵇ 16))
below-0x10000 d₃ d₂ d₁ d₀ p₁ p₀ =
  trans (shift-< d₀ (d₁ + (d₂ + d₃ * 64) * 64) (16 * 64) p₀)
    (trans (shift-< d₁ (d₂ + d₃ * 64) 16 p₁) (low-< d₂ d₃ 16 refl))

-- The width `encode_into` computes from the scalar …
choose-width : Bool → Bool → Bool → ℕ
choose-width true _ _ = 1
choose-width false true _ = 2
choose-width false false true = 3
choose-width false false false = 4

comparisons : ℕ → ℕ
comparisons s = choose-width (s <ᵇ 128) (s <ᵇ 2048) (s <ᵇ 65536)

-- … and the width of the sequence `encoded` gives.
sequence-width : Sequence → ℕ
sequence-width (one _ _) = 1
sequence-width (two _ _) = 2
sequence-width (three _ _ _) = 3
sequence-width (four _ _ _ _) = 4

choose-cong : ∀ {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ →
  choose-width a b c ≡ choose-width a′ b′ c′
choose-cong refl refl refl = refl

digit-width : ∀ d₃ d₂ d₁ d₀ →
  choose-width (((d₃ == 0) and (d₂ == 0)) and (d₁ <ᵇ 2))
    (((d₃ == 0) and (d₂ == 0)) and (d₁ <ᵇ 32)) ((d₃ == 0) and (d₂ <ᵇ 16))
    ≡ sequence-width (encoded (digits d₃ d₂ d₁ d₀))
digit-width zero zero d₁ d₀ with d₁ <ᵇ 2 | d₁ <ᵇ 32
... | true | _ = refl
... | false | true = refl
... | false | false = refl
digit-width zero (suc d₂) d₁ d₀ with suc d₂ <ᵇ 16
... | true = refl
... | false = refl
digit-width (suc d₃) d₂ d₁ d₀ = refl

<ᵇ-of : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
<ᵇ-of {zero} (s≤s _) = refl
<ᵇ-of {suc m} (s≤s below) = <ᵇ-of below

-- The width chosen by comparing the scalar is the width of its encoding.
comparison-width : ∀ {d} → Scalar d → comparisons (value d) ≡ sequence-width (encoded d)
comparison-width {digits d₃ d₂ d₁ d₀} (scalar _ b₁ b₀ _ _ _) =
  trans
    (choose-cong
      (below-0x80 d₃ d₂ d₁ d₀ (<ᵇ-of b₁) (<ᵇ-of b₀))
      (below-0x800 d₃ d₂ d₁ d₀ (<ᵇ-of b₁) (<ᵇ-of b₀))
      (below-0x10000 d₃ d₂ d₁ d₀ (<ᵇ-of b₁) (<ᵇ-of b₀)))
    (digit-width d₃ d₂ d₁ d₀)
