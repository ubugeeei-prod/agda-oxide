{-# OPTIONS --safe --without-K #-}

module natural where

-- Keep the complete digit API available at Base b and Bytes.
-- The sibling modules share the same digit type and publication proof.

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)
open import proof_prelude
  using ( sym; trans; cong; cong₂; ⊥; ⊥-elim; _⊎_; inj₁; inj₂; _×_; _,_
        ; if_then_else_; if-true; if-false; decide; _≤_; z≤n; s≤s; _<_
        ; ≤-refl; ≤-trans; ≤-step; ≤-<-absurd; compare; +-identityʳ; +-suc
        ; +-assoc; +-comm; ≤-+ʳ; +-monoʳ; +-monoˡ; +-cancelˡ; *-zeroʳ; *-suc
        ; *-distribˡ-+; *-distribʳ-+; *-assoc; *-comm; *-monoʳ; length )

open import natural_digits public
  using ( decode; cons; trim; Canonical; nil; top; more; decode-cons
        ; trim-decode; cons-canonical; trim-canonical; trim-canonical-identity
        ; shifted-zero; zero-empty )
import natural_arithmetic
import natural_division
import natural_words

module Base (b : ℕ) where
  open natural_digits.Base b public
    using ( k; value; Digits; ≤-+ˡ; interchange; Split; split; top-or-below
          ; divide; low; high; low-bound; low-high; past-digit; split-unique
          ; low-exact; high-below; cons-value; trim-value; cons-digits
          ; trim-digits; tail-canonical; positive; canonical-unique; pow; ≡-≤
          ; value-below; value-above; pow-grows; pow-mono; fits-below
          ; past-above; canonical; <ᵇ-true; <ᵇ-false; Published; retarget
          ; canonical-published; []; _∷_; exact; beyond )
  open natural_arithmetic.Base b public
    using ( head0; tail0; value-head; head-digit; tail-digits; tail-length; max
          ; max-left; max-right; add-loop; add; add-loop-digits; double
          ; carry-bound; swap-middle; rearrange; add-loop-value; add-published
          ; *-monoˡ; *-mono; square; row-carry; row; row-length; row-digits; f-k
          ; window-empty; row-value; mul-loop; zeros; zeros-value; zeros-digits
          ; zeros-length; row-split; tail-row-length; mul-loop-digits
          ; mul-loop-value; pow-+; pow-positive; mul; mul-published; Order
          ; compare-nat; decide-digit; compare-digits; by-length; order; Agrees
          ; compare-nat-agrees; dominate; digits-agree; shorter-less
          ; order-agrees; sub-loop; borrow-step; sub-after; sub; ∸-+; ∸-≤
          ; ∸-zero; +-∸; <-≤; borrowed-digit; regroup; step-room; sub-loop-value
          ; sub-loop-digits; sub-value; sub-canonical; less; same; greater
          ; is-less; is-same; is-greater )
  open natural_division.Base b public
    using ( scale-loop; scale; scale-row; scale-value; scale-canonical; shift-in
          ; shift-in-value; shift-in-canonical; half; search; probe; half-double
          ; half-mono; middle-sum; middle-above; middle-below; Next; Found
          ; found; antisym; search-found; not-greater; fits-test; digit
          ; Division; division; div-step; div-loop; module Test; Exact-division
          ; exact-division; ∸-below; step-valid; div-loop-valid; finish
          ; after-order; div-mod; div-mod-zero; Quotient; quotient-of
          ; finish-valid; div-mod-exact; at-top; fails-next )
  open natural_words.Base b public
    using ( bytes-of; high-under; bytes-of-value; bytes-of-digits; of-int
          ; of-int-value; of-int-canonical; continue-read; guard-read; to-int
          ; limit; Read; ≤-*k; guard-read-exact; to-int-exact; _++ᵈ_; value-++
          ; bytes-of-length; halves; halves-value; of-word; take; drop
          ; halves-of; low-word; value-take-drop; drop-drop; halves-split
          ; take-length; take-digits; drop-digits; half-bound; unique-at
          ; trim-length; drop-past; length-++ᵈ; halves-round-trip; digits-of
          ; double-≤; high-smaller; digits-of-value; digits-of-digits
          ; digits-of-canonical; digits-of-unique; fits; over )

------------------------------------------------------------------------
-- Bytes

-- natural.ml works in base 256 with max_bytes = 4096.
module Bytes = Base 254

bytes-value : ∀ ds → Bytes.value ds ≡ decode ds
bytes-value [] = refl
bytes-value (d ∷ ds) = cong (λ v → d + 256 * v) (bytes-value ds)

max-bytes : ℕ
max-bytes = 4096

-- 255 + 1 carries into a second byte, and with a one-byte bound it is
-- refused.
carry-into-byte : Bytes.add max-bytes (255 ∷ []) (1 ∷ []) ≡ just (0 ∷ 1 ∷ [])
carry-into-byte = refl

carry-past-bound : Bytes.add 1 (255 ∷ []) (1 ∷ []) ≡ nothing
carry-past-bound = refl

-- A product that carries into a second byte: 16 · 16 = 256. The digit
-- split counts up to its argument, so the examples stay small.
product-carries : Bytes.mul max-bytes (16 ∷ []) (16 ∷ []) ≡ just (0 ∷ 1 ∷ [])
product-carries = refl

-- 256 - 1 borrows across a byte; 5 - 9 saturates at zero.
borrow-across-byte : Bytes.sub (0 ∷ 1 ∷ []) (1 ∷ []) ≡ (255 ∷ [])
borrow-across-byte = refl

saturates : Bytes.sub (5 ∷ []) (9 ∷ []) ≡ []
saturates = refl

-- Division by zero is refused. Evaluated divisions are left to the
-- executable cases: the model's digit split counts up to its argument, and
-- every probe of the binary search splits a product of up to k² - 1.
divides-by-zero : Bytes.div-mod (7 ∷ []) [] ≡ nothing
divides-by-zero = refl

-- The constants of to_int, of_word and low_word on 64-bit hosts: the guard
-- max_int lsr 8, the limit it gives, which is max_int itself, below 2^64,
-- and the halves of 2^32.
max-int-guard : ℕ
max-int-guard = 18014398509481983

guard-limit : Bytes.limit max-int-guard ≡ 4611686018427387903
guard-limit = refl

limit-below-word : (Bytes.limit max-int-guard <ᵇ Bytes.pow 8) ≡ true
limit-below-word = refl

half-word : Bytes.pow 4 ≡ 4294967296
half-word = refl

-- So to_int reads exactly the canonical values up to max_int.
to-int-bytes : ∀ xs → Canonical xs → Bytes.Digits xs →
  Bytes.Read max-int-guard (Bytes.value xs) (Bytes.to-int max-int-guard xs)
to-int-bytes xs cx dx =
  Bytes.to-int-exact max-int-guard xs cx dx
    (Bytes.<ᵇ-true (Bytes.limit max-int-guard) (Bytes.pow 8) limit-below-word)

-- of_word ~high ~low writes both halves of 32 bits, and low_word reads them
-- back.
word-round-trip : ∀ high low → high < Bytes.pow 4 → low < Bytes.pow 4 →
  Bytes.low-word (Bytes.of-word high low) ≡ (high , low)
word-round-trip = Bytes.halves-round-trip 4

-- of_int reads back every n below 2^64, max_int included.
of-int-bytes : ∀ n → n < Bytes.pow 8 → Bytes.value (Bytes.of-int n) ≡ n
of-int-bytes = Bytes.of-int-value

------------------------------------------------------------------------
-- of_digits

-- `of_digits ~radix` over character codes. A digit is '0'..'9', 'A'..'F'
-- or 'a'..'f', and anything else counts as 16, which no radix admits. An
-- underscore directly after a digit is skipped, and the input must end
-- after a digit. Each digit takes `mul value radix` and then `add … digit`.
-- By `mul-published` and `add-published`, each refuses exactly when its
-- result reaches 2^(8 · max_bytes); `checked` stands for that limit L.
module Numerals where

  open import Agda.Builtin.Nat using (_==_)

  and : Bool → Bool → Bool
  and true b = b
  and false b = false

  within : ℕ → ℕ → ℕ → Bool
  within low high c = and (low <ᵇ suc c) (c <ᵇ suc high)

  digit-of : ℕ → ℕ
  digit-of c =
    if within 48 57 c then c ∸ 48
    else (if within 65 70 c then c ∸ 55
    else (if within 97 102 c then c ∸ 87 else 16))

  underscore : ℕ
  underscore = 95

  checked : ℕ → ℕ → Maybe ℕ
  checked L w = if w <ᵇ L then just w else nothing

  mutual
    -- The loop with the bound, as natural.ml runs it.
    loop : ℕ → ℕ → List ℕ → Bool → ℕ → Maybe ℕ
    loop r L [] after v = if after then just v else nothing
    loop r L (c ∷ cs) after v = skip-or-digit r L c cs v (and after (c == underscore))

    skip-or-digit : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool → Maybe ℕ
    skip-or-digit r L c cs v true = loop r L cs false v
    skip-or-digit r L c cs v false =
      if digit-of c <ᵇ r then scaled r L cs (digit-of c) (checked L (v * r)) else nothing

    scaled : ℕ → ℕ → List ℕ → ℕ → Maybe ℕ → Maybe ℕ
    scaled r L cs n nothing = nothing
    scaled r L cs n (just s) = added r L cs (checked L (s + n))

    added : ℕ → ℕ → List ℕ → Maybe ℕ → Maybe ℕ
    added r L cs nothing = nothing
    added r L cs (just w) = loop r L cs true w

  of-digits : ℕ → ℕ → List ℕ → Maybe ℕ
  of-digits r L cs =
    if r <ᵇ 2 then nothing else (if 16 <ᵇ r then nothing else loop r L cs false 0)

  mutual
    -- The same grammar and value with no bound.
    parse : ℕ → List ℕ → Bool → ℕ → Maybe ℕ
    parse r [] after v = if after then just v else nothing
    parse r (c ∷ cs) after v = parse-step r c cs v (and after (c == underscore))

    parse-step : ℕ → ℕ → List ℕ → ℕ → Bool → Maybe ℕ
    parse-step r c cs v true = parse r cs false v
    parse-step r c cs v false =
      if digit-of c <ᵇ r then parse r cs true (v * r + digit-of c) else nothing

  bound : ℕ → Maybe ℕ → Maybe ℕ
  bound L nothing = nothing
  bound L (just w) = checked L w

  -- The accumulator only grows, for a radix of at least one.
  ≤-*r : ∀ v r → 1 ≤ r → v ≤ v * r
  ≤-*r v (suc r) p = ≤-trans (≡-≤′ (sym (+-identityʳ v)))
    (≤-trans (+-monoʳ v z≤n) (≡-≤′ (sym (*-suc v r))))
    where
    ≡-≤′ : ∀ {m n} → m ≡ n → m ≤ n
    ≡-≤′ {m} refl = ≤-refl m

  data Grows (v : ℕ) : Maybe ℕ → Set where
    none : Grows v nothing
    some : ∀ {w} → v ≤ w → Grows v (just w)

  mutual
    parse-grows : ∀ r cs after v → 1 ≤ r → Grows v (parse r cs after v)
    parse-grows r [] true v p = some (≤-refl v)
    parse-grows r [] false v p = none
    parse-grows r (c ∷ cs) after v p =
      step-grows r c cs v p (and after (c == underscore))

    step-grows : ∀ r c cs v → 1 ≤ r → ∀ b → Grows v (parse-step r c cs v b)
    step-grows r c cs v p true = parse-grows r cs false v p
    step-grows r c cs v p false =
      decide (digit-of c <ᵇ r)
        (λ ok → subst-grows (if-true ok)
          (weaken (≤-trans (≤-*r v r p) (≤-+ʳ (v * r) (digit-of c)))
            (parse-grows r cs true (v * r + digit-of c) p)))
        (λ bad → subst-grows (if-false bad) none)
      where
      subst-grows : ∀ {m n} → m ≡ n → Grows v n → Grows v m
      subst-grows refl g = g
      weaken : ∀ {u m} → v ≤ u → Grows u m → Grows v m
      weaken le none = none
      weaken le (some p) = some (≤-trans le p)

  <ᵇ-true′ : ∀ m n → (m <ᵇ n) ≡ true → m < n
  <ᵇ-true′ zero (suc n) p = s≤s z≤n
  <ᵇ-true′ (suc m) (suc n) p = s≤s (<ᵇ-true′ m n p)

  <ᵇ-false′ : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
  <ᵇ-false′ m zero p = z≤n
  <ᵇ-false′ (suc m) (suc n) p = s≤s (<ᵇ-false′ m n p)

  ≤-<ᵇ′ : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
  ≤-<ᵇ′ {m} {zero} z≤n = refl
  ≤-<ᵇ′ (s≤s p) = ≤-<ᵇ′ p

  -- A result at or past the limit is refused.
  past-bound : ∀ L {u} m → L ≤ u → Grows u m → bound L m ≡ nothing
  past-bound L m le none = refl
  past-bound L (just w) le (some p) = if-false (≤-<ᵇ′ (≤-trans le p))

  -- The bound is exact: the bounded loop is the unbounded parse with its
  -- result checked against the limit. A refusal from mul or add happens
  -- exactly when the final value would reach the limit.
  mutual
    loop-exact : ∀ r L cs after v → 1 ≤ r → v < L →
      loop r L cs after v ≡ bound L (parse r cs after v)
    loop-exact r L [] true v p lt = sym (if-true (<ᵇ-true″ lt))
      where
      <ᵇ-true″ : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
      <ᵇ-true″ {zero} {suc n} (s≤s le) = refl
      <ᵇ-true″ {suc m} {suc n} (s≤s le) = <ᵇ-true″ le
    loop-exact r L [] false v p lt = refl
    loop-exact r L (c ∷ cs) after v p lt =
      step-exact r L c cs v p lt (and after (c == underscore))

    step-exact : ∀ r L c cs v → 1 ≤ r → v < L → ∀ b →
      skip-or-digit r L c cs v b ≡ bound L (parse-step r c cs v b)
    step-exact r L c cs v p lt true = loop-exact r L cs false v p lt
    step-exact r L c cs v p lt false =
      decide (digit-of c <ᵇ r)
        (λ ok → trans (if-true ok) (trans (digit-exact ok) (cong (bound L) (sym (if-true ok)))))
        (λ bad → trans (if-false bad) (cong (bound L) (sym (if-false bad))))
      where
      n = digit-of c
      digit-exact : (n <ᵇ r) ≡ true →
        scaled r L cs n (checked L (v * r)) ≡ bound L (parse r cs true (v * r + n))
      digit-exact ok =
        decide (v * r <ᵇ L)
          (λ s< → trans (cong (scaled r L cs n) (if-true s<))
            (decide (v * r + n <ᵇ L)
              (λ w< → trans (cong (added r L cs) (if-true w<))
                (loop-exact r L cs true (v * r + n) p (<ᵇ-true′ _ _ w<)))
              (λ w≥ → trans (cong (added r L cs) (if-false w≥))
                (sym (past-bound L (parse r cs true (v * r + n)) (<ᵇ-false′ _ _ w≥)
                  (parse-grows r cs true (v * r + n) p))))))
          (λ s≥ → trans (cong (scaled r L cs n) (if-false s≥))
            (sym (past-bound L (parse r cs true (v * r + n))
              (≤-trans (<ᵇ-false′ _ _ s≥) (≤-+ʳ (v * r) n))
              (parse-grows r cs true (v * r + n) p))))

  -- The grammar: an empty input and a trailing underscore are refused, a
  -- leading or doubled underscore is not a digit in any radix up to 16,
  -- and an underscore between two digits does not change the value.
  empty-refused : ∀ r v → parse r [] false v ≡ nothing
  empty-refused r v = refl

  underscore-not-digit : ∀ r → r ≤ 16 → (digit-of underscore <ᵇ r) ≡ false
  underscore-not-digit r le = ≤-<ᵇ′ le

  leading-underscore : ∀ r cs v → r ≤ 16 → parse r (underscore ∷ cs) false v ≡ nothing
  leading-underscore r cs v le = if-false (underscore-not-digit r le)

  doubled-underscore : ∀ r cs v → r ≤ 16 →
    parse r (underscore ∷ underscore ∷ cs) true v ≡ nothing
  doubled-underscore r cs v le = if-false (underscore-not-digit r le)

  -- A digit reads the same after a digit or after a skipped underscore.
  digit-any-state : ∀ r c cs v → (c == underscore) ≡ false →
    parse r (c ∷ cs) true v ≡ parse r (c ∷ cs) false v
  digit-any-state r c cs v not-sep = cong (parse-step r c cs v) not-sep

  separator-neutral : ∀ r c cs v → (c == underscore) ≡ false →
    parse r (underscore ∷ c ∷ cs) true v ≡ parse r (c ∷ cs) true v
  separator-neutral r c cs v not-sep = sym (digit-any-state r c cs v not-sep)

  -- With the radix check: radixes outside 2 .. 16 are refused.
  radix-small : ∀ L cs → of-digits 1 L cs ≡ nothing
  radix-small L cs = refl

  radix-large : ∀ L cs → of-digits 17 L cs ≡ nothing
  radix-large L cs = refl

  -- "1_0" in radix 10 is ten; "f" in radix 16 is fifteen.
  ten : of-digits 10 1000 (49 ∷ 95 ∷ 48 ∷ []) ≡ just 10
  ten = refl

  fifteen : of-digits 16 1000 (102 ∷ []) ≡ just 15
  fifteen = refl

  -- The limit: 1000 in radix 10 is refused with a limit of 1000.
  at-limit : of-digits 10 1000 (49 ∷ 48 ∷ 48 ∷ 48 ∷ []) ≡ nothing
  at-limit = refl

------------------------------------------------------------------------
-- to_string

-- `to_string` divides by 10^9 until zero, which yields the canonical
-- base-10^9 digits, and prints the most significant chunk with
-- string_of_int and every other with %09d. Digits are listed from the
-- least significant: %09d of a chunk is its nine decimal digits, and
-- string_of_int of the top chunk is the same digits trimmed.
-- Both bases are parameters: the digit base k = 2 + d and the chunk base
-- 2 + c, with the hypothesis that a chunk holds nine digits. natural.ml
-- uses d = 8 and c = 999999998, which `chunk-is-billion` checks.
-- Instantiating either base at a literal makes ag2o unfold a product such
-- as `1000000000 * v` for a variable v one step at a time (decision 1333).
chunk-is-billion : Base.pow 8 9 ≡ suc (suc 999999998)
chunk-is-billion = refl

module ToString (d c : ℕ) (chunk-power : Base.pow d 9 ≡ suc (suc c)) where

  module Decimal = Base d
  module Chunks = Base c

  render : List ℕ → List ℕ
  render [] = 0 ∷ []
  render (d ∷ []) = trim (Decimal.bytes-of 9 d)
  render (d ∷ e ∷ es) = Decimal._++ᵈ_ (Decimal.bytes-of 9 d) (render (e ∷ es))

  to-string : ℕ → List ℕ
  to-string zero = 0 ∷ []
  to-string (suc v) = render (Chunks.digits-of (suc v) (suc v))

  render-value : ∀ d ds → Chunks.Digits (d ∷ ds) →
    Decimal.value (render (d ∷ ds)) ≡ Chunks.value (d ∷ ds)
  render-value d [] (d< Chunks.∷ Chunks.[]) =
    trans (Decimal.trim-value (Decimal.bytes-of 9 d))
      (trans (Decimal.bytes-of-value 9 d (≤-trans d< (Decimal.≡-≤ (sym chunk-power))))
        (sym (trans (cong (d +_) (*-zeroʳ Chunks.k)) (+-identityʳ d))))
  render-value d (e ∷ es) (d< Chunks.∷ de) =
    trans (Decimal.value-++ (Decimal.bytes-of 9 d) (render (e ∷ es)))
      (trans (cong₂ (λ a n → a + Decimal.pow n * Decimal.value (render (e ∷ es)))
          (Decimal.bytes-of-value 9 d (≤-trans d< (Decimal.≡-≤ (sym chunk-power))))
          (Decimal.bytes-of-length 9 d))
        (cong₂ (λ p v → d + p * v) chunk-power (render-value e es de)))

  render-digits : ∀ d ds → Decimal.Digits (render (d ∷ ds))
  render-digits d [] = Decimal.trim-digits (Decimal.bytes-of-digits 9 d)
  render-digits d (e ∷ es) = append (Decimal.bytes-of-digits 9 d) (render-digits e es)
    where
    append : ∀ {xs ys} → Decimal.Digits xs → Decimal.Digits ys → Decimal.Digits (Decimal._++ᵈ_ xs ys)
    append Decimal.[] dy = dy
    append (lt Decimal.∷ dx) dy = lt Decimal.∷ append dx dy

  -- A canonical list after any digits stays canonical.
  canonical-append : ∀ xs {y ys} → Canonical (y ∷ ys) → Canonical (Decimal._++ᵈ_ xs (y ∷ ys))
  canonical-append [] c = c
  canonical-append (x ∷ []) {y} {ys} c = more x y ys c
  canonical-append (x ∷ x′ ∷ xs) {y} {ys} c =
    more x x′ (Decimal._++ᵈ_ xs (y ∷ ys)) (canonical-append (x′ ∷ xs) c)

  data Shape (zs : List ℕ) : Set where
    cons-shape : ∀ y ys → zs ≡ y ∷ ys → Canonical (y ∷ ys) → Shape zs

  shape-of : ∀ zs → Canonical zs → 1 ≤ Decimal.value zs → Shape zs
  shape-of [] c ()
  shape-of (y ∷ ys) c p = cons-shape y ys refl c

  render-canonical : ∀ d ds → Canonical (d ∷ ds) → Chunks.Digits (d ∷ ds) →
    Canonical (render (d ∷ ds))
  render-canonical d [] c dd = trim-canonical (Decimal.bytes-of 9 d)
  render-canonical d (e ∷ es) (more d e es c) (d< Chunks.∷ de) =
    attach (shape-of (render (e ∷ es)) (render-canonical e es c de)
      (≤-trans (Chunks.positive c) (Decimal.≡-≤ (sym (render-value e es de)))))
    where
    attach : Shape (render (e ∷ es)) → Canonical (render (d ∷ e ∷ es))
    attach (cons-shape y ys eq c′) =
      subst-canonical (cong (Decimal._++ᵈ_ (Decimal.bytes-of 9 d)) eq)
        (canonical-append (Decimal.bytes-of 9 d) c′)
      where
      subst-canonical : ∀ {xs ys} → xs ≡ ys → Canonical ys → Canonical xs
      subst-canonical refl c = c

  -- So to_string prints exactly the decimal digits of the value without
  -- leading zeros: the unique canonical decimal encoding, or "0".
  to-string-zero : to-string 0 ≡ 0 ∷ []
  to-string-zero = refl

  chunks-of : ∀ v → Canonical (Chunks.digits-of (suc v) (suc v)) × Chunks.Digits (Chunks.digits-of (suc v) (suc v))
  chunks-of v =
    Chunks.digits-of-canonical (suc v) (suc v) (≤-refl (suc v)) ,
    Chunks.digits-of-digits (suc v) (suc v)

  to-string-value : ∀ v → Decimal.value (to-string (suc v)) ≡ suc v
  to-string-value v = at (Chunks.digits-of (suc v) (suc v)) refl
    where
    at : ∀ cs → Chunks.digits-of (suc v) (suc v) ≡ cs → Decimal.value (render cs) ≡ suc v
    at [] eq = ⊥-elim (absurd (trans (sym (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      (cong Chunks.value eq)))
      where
      absurd : suc v ≡ 0 → ⊥
      absurd ()
    at (d ∷ ds) eq =
      trans (render-value d ds (subst-digits eq (Chunks.digits-of-digits (suc v) (suc v))))
        (trans (cong Chunks.value (sym eq)) (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      where
      subst-digits : ∀ {xs ys} → xs ≡ ys → Chunks.Digits xs → Chunks.Digits ys
      subst-digits refl d = d

  to-string-canonical : ∀ v → Canonical (to-string (suc v)) × Decimal.Digits (to-string (suc v))
  to-string-canonical v = at (Chunks.digits-of (suc v) (suc v)) refl
    where
    at : ∀ cs → Chunks.digits-of (suc v) (suc v) ≡ cs →
      Canonical (render cs) × Decimal.Digits (render cs)
    at [] eq = ⊥-elim (absurd (trans (sym (Chunks.digits-of-value (suc v) (suc v) (≤-refl (suc v))))
      (cong Chunks.value eq)))
      where
      absurd : suc v ≡ 0 → ⊥
      absurd ()
    at (d ∷ ds) eq =
      render-canonical d ds (subst-c eq (Chunks.digits-of-canonical (suc v) (suc v) (≤-refl (suc v))))
        (subst-d eq (Chunks.digits-of-digits (suc v) (suc v))) ,
      render-digits d ds
      where
      subst-c : ∀ {xs ys} → xs ≡ ys → Canonical xs → Canonical ys
      subst-c refl c = c
      subst-d : ∀ {xs ys} → xs ≡ ys → Chunks.Digits xs → Chunks.Digits ys
      subst-d refl d = d

  to-string-unique : ∀ v xs → Canonical xs → Decimal.Digits xs →
    Decimal.value xs ≡ suc v → to-string (suc v) ≡ xs
  to-string-unique v xs cx dx eq = pick (to-string-canonical v)
    where
    pick : Canonical (to-string (suc v)) × Decimal.Digits (to-string (suc v)) → to-string (suc v) ≡ xs
    pick (c , d) = Decimal.canonical-unique c cx d dx (trans (to-string-value v) (sym eq))
