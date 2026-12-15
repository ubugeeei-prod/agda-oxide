{-# OPTIONS --safe --without-K #-}
module nat128_limbs where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _<_)

checked : Nat → Nat → Maybe Nat
checked limit n with n < limit
... | true = just n
... | false = nothing

exact : ∀ limit n → (n < limit) ≡ true → checked limit n ≡ just n
exact limit n p with n < limit
... | true = refl
... | false with p
...   | ()

overflow : ∀ limit n → (n < limit) ≡ false → checked limit n ≡ nothing
overflow limit n p with n < limit
... | false = refl
... | true with p
...   | ()

-- Restoring division, as in div_mod. Append one bit at the low end
-- of the prefix already read, starting with the most significant bit.
-- The same invariant covers leading zeroes and arbitrary input widths.
module Division where
  infixl 5 _▻_

  data Bits : Set where
    start : Bits
    _▻_ : Bits → Bool → Bits

  shift : Nat → Bool → Nat
  shift zero false = 0
  shift zero true = 1
  shift (suc n) b = suc (suc (shift n b))

  value : Bits → Nat
  value start = 0
  value (xs ▻ b) = shift (value xs) b

  -- A prefix of width w has capacity 2^w.
  capacity : Bits → Nat
  capacity start = 1
  capacity (xs ▻ b) = shift (capacity xs) false

  record State : Set where
    constructor pair
    field
      quotient remainder : Nat
  open State using (quotient; remainder)

  step : Nat → State → Bool → State
  step d (pair q r) b with shift r b < d
  ... | true = pair (shift q false) (shift r b)
  ... | false = pair (shift q true) (shift r b - d)

  scan : Nat → Bits → State
  scan d start = pair 0 0
  scan d (xs ▻ b) = step d (scan d xs) b

  divide : Bits → Nat → Maybe State
  divide xs zero = nothing
  divide xs (suc d) = just (scan (suc d) xs)

  record Valid (d : Nat) (xs : Bits) (s : State) : Set where
    constructor valid
    field
      reconstruct : value xs ≡ quotient s * d + remainder s
      reduced : (remainder s < d) ≡ true
      fits : (quotient s < capacity xs) ≡ true

  -- Doubling and appending either bit preserves a strict upper bound
  -- when the bound is doubled too.
  shift-bound : ∀ n k b → (n < k) ≡ true → (shift n b < shift k false) ≡ true
  shift-bound zero (suc k) false h = refl
  shift-bound zero (suc k) true h = refl
  shift-bound (suc n) (suc k) b h = shift-bound n k b h

  prefix-fits : ∀ xs → (value xs < capacity xs) ≡ true
  prefix-fits start = refl
  prefix-fits (xs ▻ b) = shift-bound (value xs) (capacity xs) b (prefix-fits xs)

  +-suc : ∀ x y → x + suc y ≡ suc (x + y)
  +-suc zero y = refl
  +-suc (suc x) y rewrite +-suc x y = refl

  assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
  assoc zero y z = refl
  assoc (suc x) y z rewrite assoc x y z = refl

  swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
  swap zero y z = refl
  swap (suc x) y z rewrite +-suc y (x + z) | swap x y z = refl

  distribute : ∀ x y d → (x + y) * d ≡ x * d + y * d
  distribute zero y d = refl
  distribute (suc x) y d rewrite distribute x y d | assoc d (x * d) (y * d) = refl

  double : ∀ x → shift x false ≡ x + x
  double zero = refl
  double (suc x) rewrite +-suc x x | double x = refl

  set-bit : ∀ x → shift x true ≡ suc (shift x false)
  set-bit zero = refl
  set-bit (suc x) rewrite set-bit x = refl

  shift-sum : ∀ x y b → shift (x + y) b ≡ (x + x) + shift y b
  shift-sum zero y b = refl
  shift-sum (suc x) y b rewrite +-suc x x | shift-sum x y b = refl

  -- Before subtraction, the new prefix is the doubled quotient times
  -- the divisor plus the shifted remainder.
  advance : ∀ x q d r b → x ≡ q * d + r →
    shift x b ≡ shift q false * d + shift r b
  advance x q d r b refl rewrite double q | distribute q q d = shift-sum (q * d) r b

  restore : ∀ n d → (n < d) ≡ false → d + (n - d) ≡ n
  restore n zero h = refl
  restore (suc n) (suc d) h rewrite restore n d h = refl

  subtract-once : ∀ n d k → (n < d) ≡ false → (n < d + k) ≡ true →
    (n - d < k) ≡ true
  subtract-once n zero k h p = p
  subtract-once (suc n) (suc d) k h p = subtract-once n d k h p

  -- Subtracting d from the remainder pays for setting the quotient bit.
  adjust : ∀ x q d n → x ≡ shift q false * d + n → (n < d) ≡ false →
    x ≡ shift q true * d + (n - d)
  adjust x q d n p h
    rewrite set-bit q | assoc d (shift q false * d) (n - d)
          | swap d (shift q false * d) (n - d) | restore n d h = p

  reduced-after : ∀ r d b → (r < d) ≡ true → (shift r b < d) ≡ false →
    (shift r b - d < d) ≡ true
  reduced-after r d b p h with shift-bound r d b p
  ... | bound rewrite double d = subtract-once (shift r b) d d h bound

  step-valid : ∀ d xs s b → Valid d xs s → Valid d (xs ▻ b) (step d s b)
  step-valid d xs (pair q r) b (valid eq lt fit) with shift r b < d in cmp
  ... | true = valid (advance (value xs) q d r b eq) cmp
    (shift-bound q (capacity xs) false fit)
  ... | false = valid (adjust (value (xs ▻ b)) q d (shift r b) (advance (value xs) q d r b eq) cmp)
    (reduced-after r d b lt cmp) (shift-bound q (capacity xs) true fit)

  invariant : ∀ d xs → Valid (suc d) xs (scan (suc d) xs)
  invariant d start = valid refl refl refl
  invariant d (xs ▻ b) = step-valid (suc d) xs (scan (suc d) xs) b (invariant d xs)

  correct : ∀ xs d s → divide xs d ≡ just s → Valid d xs s
  correct xs (suc d) ._ refl = invariant d xs

  only-zero : ∀ xs d → divide xs d ≡ nothing → d ≡ 0
  only-zero xs zero h = refl

  -- div_mod ignores the carry from multiply_add remainder 2 bit.
  -- Even before subtraction, the shifted remainder fits in the width
  -- of the consumed prefix, hence in the full input buffer.
  loosen : ∀ n k → (n < k) ≡ true → (n < suc k) ≡ true
  loosen zero k p = refl
  loosen (suc n) (suc k) p = loosen n k p

  drop-left : ∀ a r k → (a + r < k) ≡ true → (r < k) ≡ true
  drop-left zero r k p = p
  drop-left (suc a) r (suc k) p = loosen r k (drop-left a r k p)

  remainder-fits : ∀ d xs s → Valid d xs s → (remainder s < capacity xs) ≡ true
  remainder-fits d xs (pair q r) (valid eq lt fit) with prefix-fits xs
  ... | bound rewrite eq = drop-left (q * d) r (capacity xs) bound

  no-lost-carry : ∀ d xs b →
    checked (capacity (xs ▻ b)) (shift (remainder (scan (suc d) xs)) b) ≡
    just (shift (remainder (scan (suc d) xs)) b)
  no-lost-carry d xs b =
    exact (capacity (xs ▻ b)) _ (shift-bound _ (capacity xs) b
      (remainder-fits (suc d) xs _ (invariant d xs)))

  example : divide (start ▻ true ▻ true ▻ false ▻ true) 3 ≡ just (pair 4 1)
  example = refl

-- The multiply_add pass used by div_mod, specialized to multiplier two.
-- The implementation uses base 256 and 16 big-endian digits. Keep both
-- parameters general so that each suffix can pass its carry to the left.
module Limbs (base : Nat) where
  open Division using (shift; shift-bound; advance; set-bit; reduced-after;
                       restore; assoc; swap; distribute)

  record Digit : Set where
    constructor digit
    field
      raw : Nat
      bounded : (raw < base) ≡ true
  open Digit using (raw; bounded)

  infixl 5 _▹_
  data Buffer : Nat → Set where
    empty : Buffer zero
    _▹_ : ∀ {n} → Buffer n → Digit → Buffer (suc n)

  decode : ∀ {n} → Buffer n → Nat
  decode empty = 0
  decode (xs ▹ x) = decode xs * base + raw x

  limit : Nat → Nat
  limit zero = 1
  limit (suc n) = limit n * base

  spill : Bool → Nat → Nat
  spill false k = 0
  spill true k = k

  reverse : ∀ {x y : Nat} → x ≡ y → y ≡ x
  reverse refl = refl

  chain : ∀ {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
  chain refl p = p

  -- A digit doubled with its incoming bit is below twice the base.
  -- At base 256, the low digit and outgoing bit describe the low
  -- eight bits and the single remaining high bit of that integer.
  record Split (v : Nat) : Set where
    constructor split
    field
      high : Bool
      low : Digit
      equation : v ≡ spill high base + raw low

  split-digit : ∀ x b → Split (shift (raw x) b)
  split-digit (digit x lt) b with shift x b < base in cmp
  ... | true = split false (digit (shift x b) cmp) refl
  ... | false = split true (digit (shift x b - base) (reduced-after x base b lt cmp))
    (reverse (restore (shift x b) base cmp))

  -- Moving the high bit into the next digit leaves the value unchanged.
  fuse : ∀ q x b c y → shift x b ≡ spill c base + y →
    shift (q * base + x) b ≡ shift q c * base + y
  fuse q x b false y eq rewrite advance (q * base + x) q base x b refl | eq = refl
  fuse q x b true y eq
    rewrite advance (q * base + x) q base x b refl | eq | set-bit q
          | assoc base (shift q false * base) y
          | swap base (shift q false * base) y = refl

  extend : ∀ n c q x y → q ≡ spill c (limit n) + x →
    q * base + y ≡ spill c (limit (suc n)) + (x * base + y)
  extend n false q x y refl = refl
  extend n true q x y refl
    rewrite distribute (limit n) x base | assoc (limit n * base) (x * base) y = refl

  record Pass (n v : Nat) : Set where
    constructor pass
    field
      carry : Bool
      output : Buffer n
      conservation : v ≡ spill carry (limit n) + decode output

  -- Process the least significant digit first. The result keeps the
  -- original width and accounts for the final carry at weight base^n.
  run : ∀ {n} (xs : Buffer n) b → Pass n (shift (decode xs) b)
  run empty false = pass false empty refl
  run empty true = pass true empty refl
  run {suc n} (xs ▹ x) b with split-digit x b
  ... | split c y eq with run xs c
  ...   | pass top ys p = pass top (ys ▹ y)
    (chain (fuse (decode xs) (raw x) b c (raw y) eq)
      (extend n top (shift (decode xs) c) (decode ys) (raw y) p))

  widen : ∀ x k extra → (x < k) ≡ true → (x < k + extra) ≡ true
  widen zero (suc k) extra lt = refl
  widen (suc x) (suc k) extra lt = widen x k extra lt

  offset : ∀ a x k → (x < k) ≡ true → (a + x < a + k) ≡ true
  offset zero x k lt = lt
  offset (suc a) x k lt = offset a x k lt

  append-bound : ∀ q k x → (q < k) ≡ true → (x < base) ≡ true →
    (q * base + x < k * base) ≡ true
  append-bound zero (suc k) x h lt = widen x base (k * base) lt
  append-bound (suc q) (suc k) x h lt rewrite assoc base (q * base) x =
    offset base (q * base + x) (k * base) (append-bound q k x h lt)

  bounded-buffer : ∀ {n} (xs : Buffer n) → (decode xs < limit n) ≡ true
  bounded-buffer empty = refl
  bounded-buffer {suc n} (xs ▹ x) =
    append-bound (decode xs) (limit n) (raw x) (bounded-buffer xs) (bounded x)

  beyond : ∀ k r → (k + r < k) ≡ false
  beyond zero r = refl
  beyond (suc k) r = beyond k r

  -- The caller can read the output on success. A set carry reports
  -- overflow. This decision agrees exactly with checked arithmetic.
  result : ∀ {n v} → Pass n v → Maybe Nat
  result (pass false ys _) = just (decode ys)
  result (pass true ys _) = nothing

  checked-pass : ∀ {n v} (p : Pass n v) → result p ≡ checked (limit n) v
  checked-pass {n} (pass false ys refl)
    rewrite exact (limit n) (decode ys) (bounded-buffer ys) = refl
  checked-pass {n} (pass true ys refl)
    rewrite overflow (limit n) (limit n + decode ys) (beyond (limit n) (decode ys)) = refl

  -- Connect the limb pass to the restoring division invariant. The
  -- buffer stores the current remainder and has space for the prefix
  -- including the next bit. Hence the actual pass has no final carry.
  open Division using (scan; Bits; _▻_; capacity; invariant; remainder-fits)
  open Division.State using (remainder)

  division-pass : ∀ {n} (xs : Buffer n) d (prefix : Bits) b extra →
    decode xs ≡ remainder (scan (suc d) prefix) →
    limit n ≡ capacity (prefix ▻ b) + extra →
    result (run xs b) ≡ just (shift (remainder (scan (suc d) prefix)) b)
  division-pass {n} xs d prefix b extra stored space
    rewrite checked-pass (run xs b) | stored | space =
    exact (capacity (prefix ▻ b) + extra) _
      (widen _ (capacity (prefix ▻ b)) extra
        (shift-bound _ (capacity prefix) b
          (remainder-fits (suc d) prefix _ (invariant d prefix))))

module Bytes where
  open Limbs 256 using
    (Digit; digit; Buffer; empty; _▹_; decode; spill; chain; Split; split-digit;
     Pass; run; result; checked-pass)
  open Division using (shift)

  Word : Set
  Word = Buffer 16

  bit : Bool → Nat
  bit false = 0
  bit true = 1

  multiply-add : ∀ x b → x * 2 + bit b ≡ shift x b
  multiply-add zero false = refl
  multiply-add zero true = refl
  multiply-add (suc x) b rewrite multiply-add x b = refl

  -- One iteration of the loop decomposes the temporary into the
  -- outgoing carry and the byte to write back.
  byte-equation : ∀ x b →
    Digit.raw x * 2 + bit b ≡
    spill (Split.high (split-digit x b)) 256 + Digit.raw (Split.low (split-digit x b))
  byte-equation x b =
    chain (multiply-add (Digit.raw x) b) (Split.equation (split-digit x b))

  -- Each multiply_add temporary is at most 511. This is why a single
  -- bit suffices for the carry even when the low byte is 255.
  intermediate : ∀ x b → (Digit.raw x * 2 + bit b < 512) ≡ true
  intermediate x b rewrite multiply-add (Digit.raw x) b =
    Division.shift-bound (Digit.raw x) 256 b (Digit.bounded x)

  shift-word : ∀ (xs : Word) b → Pass 16 (shift (decode xs) b)
  shift-word xs b = run xs b

  -- The low byte passes its top bit to the high byte.
  crosses-byte : result (run (empty ▹ digit 0 refl ▹ digit 255 refl) true) ≡ just 511
  crosses-byte = checked-pass (run (empty ▹ digit 0 refl ▹ digit 255 refl) true)

  -- With one byte available, shifting 128 sets the final carry.
  overflows : result (run (empty ▹ digit 128 refl) false) ≡ nothing
  overflows = checked-pass (run (empty ▹ digit 128 refl) false)

-- A fixed-width register with its least significant bit first.
-- Model land pointwise and lsr by discarding low bits and inserting
-- zeroes at the high end. The width is independent of the buffer size.
module Register where
  open Division using (shift; shift-bound; double; shift-sum; assoc; swap)

  infixr 5 _∷_
  data Word : Nat → Set where
    [] : Word zero
    _∷_ : ∀ {n} → Bool → Word n → Word (suc n)

  value : ∀ {n} → Word n → Nat
  value [] = 0
  value (b ∷ w) = shift (value w) b

  power : Nat → Nat
  power zero = 1
  power (suc k) = shift (power k) false

  fits : ∀ {n} (w : Word n) → (value w < power n) ≡ true
  fits [] = refl
  fits {suc n} (b ∷ w) = shift-bound (value w) (power n) b (fits w)

  and : Bool → Bool → Bool
  and a true = a
  and a false = false

  land : ∀ {n} → Word n → Word n → Word n
  land [] [] = []
  land (a ∷ x) (b ∷ y) = and a b ∷ land x y

  mask : Nat → (n : Nat) → Word n
  mask k zero = []
  mask zero (suc n) = false ∷ mask zero n
  mask (suc k) (suc n) = true ∷ mask k n

  fill : ∀ {n} → Word n → Word (suc n)
  fill [] = false ∷ []
  fill (b ∷ w) = b ∷ fill w

  lsr : ∀ {n} → Nat → Word n → Word n
  lsr zero w = w
  lsr (suc k) [] = []
  lsr (suc k) (b ∷ w) = fill (lsr k w)

  fill-value : ∀ {n} (w : Word n) → value (fill w) ≡ value w
  fill-value [] = refl
  fill-value (b ∷ w) rewrite fill-value w = refl

  cleared : ∀ {n} (w : Word n) → value (land w (mask 0 n)) ≡ 0
  cleared [] = refl
  cleared (b ∷ w) rewrite cleared w = refl

  low-fits : ∀ k {n} (w : Word n) → (value (land w (mask k n)) < power k) ≡ true
  low-fits zero w rewrite cleared w = refl
  low-fits (suc k) [] = shift-bound 0 (power k) false (low-fits k [])
  low-fits (suc k) {suc n} (b ∷ w) =
    shift-bound (value (land w (mask k n))) (power k) b (low-fits k w)

  +-zero : ∀ x → x + 0 ≡ x
  +-zero zero = refl
  +-zero (suc x) rewrite +-zero x = refl

  *-one : ∀ x → x * 1 ≡ x
  *-one zero = refl
  *-one (suc x) rewrite *-one x = refl

  duplicate : ∀ x k → x * (k + k) ≡ x * k + x * k
  duplicate zero k = refl
  duplicate (suc x) k rewrite duplicate x k | assoc k k (x * k + x * k)
    | assoc k (x * k) (k + x * k) | swap k (x * k) (x * k) = refl

  -- Reassemble the input from the shifted register and masked low bits.
  combine : ∀ q k r b →
    q * power (suc k) + shift r b ≡ shift (q * power k + r) b
  combine q k r b rewrite double (power k) | duplicate q (power k)
    | shift-sum (q * power k) r b = refl

  partition : ∀ k {n} (w : Word n) →
    value (lsr k w) * power k + value (land w (mask k n)) ≡ value w
  partition zero w rewrite cleared w | *-one (value w) | +-zero (value w) = refl
  partition (suc k) [] = refl
  partition (suc k) {suc n} (b ∷ w)
    rewrite fill-value (lsr k w)
          | combine (value (lsr k w)) k (value (land w (mask k n))) b
          | partition k w = refl

  -- Two quotient/remainder pairs with reduced remainders and the same
  -- total must agree.
  record Same (q r u v : Nat) : Set where
    constructor same
    field
      high : q ≡ u
      low : r ≡ v

  cancel : ∀ d x y → d + x ≡ d + y → x ≡ y
  cancel zero x y e = e
  cancel (suc d) x y e = cancel d x y (pred-equal e)
    where
    pred-equal : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred-equal refl = refl

  clash : ∀ {X : Set} d q r v → (v < d) ≡ true → suc q * d + r ≡ v → X
  clash d q r ._ h refl rewrite assoc d (q * d) r | Limbs.beyond d d (q * d + r) with h
  ... | ()

  increment : ∀ {q r u v} → Same q r u v → Same (suc q) r (suc u) v
  increment (same refl refl) = same refl refl

  unique : ∀ d q r u v → (r < d) ≡ true → (v < d) ≡ true →
    q * d + r ≡ u * d + v → Same q r u v
  unique d zero r zero v p h e = same refl e
  unique d (suc q) r zero v p h e = clash d q r v h e
  unique d zero r (suc u) v p h e = clash d u v r p (Limbs.reverse d e)
  unique d (suc q) r (suc u) v p h e =
    increment (unique d q r u v p h (cancel d (q * d + r) (u * d + v) aligned))
    where
    aligned : d + (q * d + r) ≡ d + (u * d + v)
    aligned = Limbs.chain d (Limbs.reverse d (assoc d (q * d) r))
      (Limbs.chain d e (assoc d (u * d) v))

  -- Specialize the split to the mask and shift in Nat128.multiply_add.
  -- The register may have any number of leading zeroes.
  open Limbs 256 using (Digit; Split; split-digit; spill; chain; reverse)

  zero-mask : ∀ n → value (mask 0 n) ≡ 0
  zero-mask zero = refl
  zero-mask (suc n) rewrite zero-mask n = refl

  mask-byte : ∀ n → value (mask 8 (8 + n)) ≡ 255
  mask-byte n rewrite zero-mask n = refl

  carry-weight : ∀ b → spill b 256 ≡ Bytes.bit b * 256
  carry-weight false = refl
  carry-weight true = refl

  byte-split : ∀ {n} (w : Word n) x b → value w ≡ Digit.raw x * 2 + Bytes.bit b →
    Same (value (lsr 8 w)) (value (land w (mask 8 n)))
      (Bytes.bit (Split.high (split-digit x b))) (Digit.raw (Split.low (split-digit x b)))
  byte-split {n} w x b represented =
    unique 256 (value (lsr 8 w)) (value (land w (mask 8 n)))
      (Bytes.bit (Split.high (split-digit x b))) (Digit.raw (Split.low (split-digit x b)))
      (low-fits 8 w) (Digit.bounded (Split.low (split-digit x b)))
      (chain (partition 8 w) (chain represented arithmetic))
    where
    arithmetic : Digit.raw x * 2 + Bytes.bit b ≡
      Bytes.bit (Split.high (split-digit x b)) * 256 + Digit.raw (Split.low (split-digit x b))
    arithmetic with Bytes.byte-equation x b
    ... | eq rewrite carry-weight (Split.high (split-digit x b)) = eq

  -- Every eight-bit input with an appended bit realizes the temporary,
  -- including in a wider register with the unused high bits set to zero.
  as-digit : Word 8 → Digit
  as-digit w = Limbs.digit (value w) (fits w)

  pad : ∀ {n} → Word n → (extra : Nat) → Word (n + extra)
  pad [] extra = mask 0 extra
  pad (b ∷ w) extra = b ∷ pad w extra

  pad-value : ∀ {n} (w : Word n) extra → value (pad w extra) ≡ value w
  pad-value [] extra = zero-mask extra
  pad-value (b ∷ w) extra rewrite pad-value w extra = refl

  append-bit : ∀ (w : Word 8) b extra →
    Same (value (lsr 8 (pad (b ∷ w) extra)))
      (value (land (pad (b ∷ w) extra) (mask 8 (9 + extra))))
      (Bytes.bit (Split.high (split-digit (as-digit w) b)))
      (Digit.raw (Split.low (split-digit (as-digit w) b)))
  append-bit w b extra = byte-split (pad (b ∷ w) extra) (as-digit w) b
    (chain (pad-value (b ∷ w) extra) (reverse (Bytes.multiply-add (value w) b)))

  -- The bit supplied to multiply_add is (digit x i lsr bit) land 1.
  -- Index zero denotes the least significant bit.
  read : ∀ {n} → Nat → Word n → Bool
  read k [] = false
  read zero (b ∷ w) = b
  read (suc k) (b ∷ w) = read k w

  fill-low : ∀ {n} (w : Word n) → read 0 (fill w) ≡ read 0 w
  fill-low [] = refl
  fill-low (b ∷ w) = refl

  shifted-low : ∀ {n} k (w : Word n) → read 0 (lsr k w) ≡ read k w
  shifted-low zero w = refl
  shifted-low (suc k) [] = refl
  shifted-low (suc k) (b ∷ w) rewrite fill-low (lsr k w) = shifted-low k w

  low-bit : ∀ {n} (w : Word n) → value (land w (mask 1 n)) ≡ Bytes.bit (read 0 w)
  low-bit [] = refl
  low-bit (false ∷ w) rewrite cleared w = refl
  low-bit (true ∷ w) rewrite cleared w = refl

  input-bit : ∀ {n} k (w : Word n) →
    value (land (lsr k w) (mask 1 n)) ≡ Bytes.bit (read k w)
  input-bit k w rewrite low-bit (lsr k w) | shifted-low k w = refl

  -- Consume bit positions k - 1 down to zero, as in div_mod.
  open Division using (Bits; _▻_)

  consume : ∀ {n} → Word n → Nat → Bits → Bits
  consume w zero p = p
  consume w (suc k) p = consume w k (p ▻ read k w)

  last-bit : ∀ {n} b (w : Word n) k p →
    consume (b ∷ w) (suc k) p ≡ consume w k p ▻ b
  last-bit b w zero p = refl
  last-bit b w (suc k) p = last-bit b w k (p ▻ read k w)

  consume-value : ∀ {n} (w : Word n) p →
    Division.value (consume w n p) ≡ Division.value p * power n + value w
  consume-value [] p rewrite *-one (Division.value p) | +-zero (Division.value p) = refl
  consume-value {suc n} (b ∷ w) p
    rewrite last-bit b w n p | consume-value w p =
    reverse (combine (Division.value p) n (value w) b)

  consume-byte : ∀ (w : Word 8) p →
    Division.value (consume w 8 p) ≡ Division.value p * 256 + Digit.raw (as-digit w)
  consume-byte w p = consume-value w p
