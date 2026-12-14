{-# OPTIONS --safe --without-K #-}
module nat128 where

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

-- Subtract big-endian digits from right to left. An incoming borrow
-- adds one to the subtrahend. An outgoing borrow adds one base to the
-- minuend, keeping the balance equation in natural numbers.
module Subtraction (base : Nat) where
  open Limbs base using
    (Digit; digit; Buffer; empty; _▹_; decode; limit; spill; reverse; chain;
     extend; Pass; pass; run; widen; offset; append-bound; bounded-buffer;
     beyond; result; division-pass)
  open Digit using (raw; bounded)
  open Bytes using (bit)
  open Division using (assoc; swap; distribute; restore; subtract-once; drop-left; +-suc)

  comm : ∀ x y → x + y ≡ y + x
  comm zero y = reverse (Register.+-zero y)
  comm (suc x) y rewrite +-suc y x | comm x y = refl

  -- A single borrow suffices, even for the largest digit plus one.
  enough : ∀ k x y b → (y < k) ≡ true → (k + x < bit b + y) ≡ false
  enough (suc k) x zero false h = refl
  enough (suc k) x zero true h = refl
  enough (suc k) x (suc y) false h = enough k x y false h
  enough (suc k) x (suc y) true h = enough k x y true h

  residue : ∀ x d → (x < d) ≡ true → (base + x < d) ≡ false →
    (base + x - d < base) ≡ true
  residue x d lt ok = subtract-once (base + x) d base ok limit-bound
    where
    limit-bound : (base + x < d + base) ≡ true
    limit-bound rewrite comm d base = offset base x d lt

  record Difference (x d : Nat) : Set where
    constructor difference
    field
      borrow : Bool
      low : Digit
      balance : spill borrow base + x ≡ d + raw low

  -- Compare x with the full subtrahend d before using truncated
  -- subtraction. The negative case writes the residue modulo base.
  subtract-digit : ∀ x y b → Difference (raw x) (bit b + raw y)
  subtract-digit (digit x lt) (digit y bound) b with x < bit b + y in cmp
  ... | false = difference false (digit (x - (bit b + y)) fits) (reverse eq)
    where
    eq = restore x (bit b + y) cmp
    fits : (x - (bit b + y) < base) ≡ true
    fits = drop-left (bit b + y) (x - (bit b + y)) base restored
      where
      restored : (bit b + y + (x - (bit b + y)) < base) ≡ true
      restored rewrite eq = lt
  ... | true = difference true
    (digit (base + x - (bit b + y)) (residue x (bit b + y) cmp ok))
    (reverse (restore (base + x) (bit b + y) ok))
    where
    ok = enough base x y b bound

  -- Regroup the two prefix values separately from the low digits.
  group-left : ∀ a u v x → ((a + u) + v) + x ≡ u + (v + (a + x))
  group-left a u v x
    rewrite assoc (a + u) v x | assoc a u (v + x)
          | swap a u (v + x) | swap a v x = refl

  group-right : ∀ i u v y z → (i + (u + y)) + (v + z) ≡ u + (v + ((i + y) + z))
  group-right i u v y z
    rewrite assoc i (u + y) (v + z) | assoc u y (v + z) | swap i u (y + (v + z))
          | swap y v z | swap i v (y + z) | assoc i y z = refl

  weight : ∀ b → bit b * base ≡ spill b base
  weight false = refl
  weight true = Register.+-zero base

  propagate : ∀ c b u v x y z → spill c base + x ≡ (bit b + y) + z →
    ((bit c + u) + v) * base + x ≡ (bit b + (u * base + y)) + (v * base + z)
  propagate c b u v x y z eq
    rewrite distribute (bit c + u) v base | distribute (bit c) u base | weight c
          | group-left (spill c base) (u * base) (v * base) x | eq
          | group-right (bit b) (u * base) (v * base) y z = refl

  record Result (n x d : Nat) : Set where
    constructor done
    field
      final : Bool
      output : Buffer n
      balance : spill final (limit n) + x ≡ d + decode output
  open Result using (final; output)

  -- Low-digit borrow c becomes the incoming bit of the prefix.
  -- The final borrow t is weighted by the entire buffer capacity.
  subtract : ∀ {n} (xs ys : Buffer n) b → Result n (decode xs) (bit b + decode ys)
  subtract empty empty false = done false empty refl
  subtract empty empty true = done true empty refl
  subtract {suc n} (xs ▹ x) (ys ▹ y) b with subtract-digit x y b
  ... | difference c z low with subtract xs ys c
  ...   | done t zs high = done t (zs ▹ z) (chain
    (reverse (extend n t ((bit c + decode ys) + decode zs) (decode xs) (raw x) (reverse high)))
    (propagate c b (decode ys) (decode zs) (raw x) (raw y) (raw z) low))

  cancel-offset : ∀ a x y → (a + x < a + y) ≡ true → (x < y) ≡ true
  cancel-offset zero x y p = p
  cancel-offset (suc a) x y p = cancel-offset a x y p

  -- A wrapped output is strictly below the capacity, so the balance
  -- equation determines the final borrow in both directions.
  classify : ∀ k x d z t → (z < k) ≡ true → spill t k + x ≡ d + z → (x < d) ≡ t
  classify k x d z false bound refl = beyond d z
  classify k x d z true bound eq = cancel-offset z x d smaller
    where
    smaller : (z + x < z + d) ≡ true
    smaller rewrite comm z x | comm z d | reverse eq | comm k x = offset x z k bound

  final-borrow : ∀ {n x d} (p : Result n x d) → (x < d) ≡ final p
  final-borrow {n} {x} {d} (done t zs eq) =
    classify (limit n) x d (decode zs) t (bounded-buffer zs) eq

  minus : ∀ d z → d + z - d ≡ z
  minus zero z = refl
  minus (suc d) z = minus d z

  -- The path taken by div_mod after the remainder reaches the divisor.
  exact-result : ∀ {n x d} (p : Result n x d) → (x < d) ≡ false → decode (output p) ≡ x - d
  exact-result {d = d} (done false zs refl) h = reverse (minus d (decode zs))
  exact-result (done true zs eq) h with final-borrow (done true zs eq)
  ... | p rewrite h with p
  ...   | ()

  -- The public sub operation saturates at zero, including equality.
  nonnegative : ∀ x y → (y < x) ≡ true → (x < y) ≡ false
  nonnegative (suc x) zero h = refl
  nonnegative (suc x) (suc y) h = nonnegative x y h

  saturated : ∀ x y → (y < x) ≡ false → x - y ≡ 0
  saturated zero zero h = refl
  saturated zero (suc y) h = refl
  saturated (suc x) (suc y) h = saturated x y h

  -- Equal-length big-endian buffers are compared lexicographically.
  -- A different prefix always decides the result before the last digit.
  choose : Bool → Bool → Bool → Bool
  choose true _ _ = true
  choose false true _ = false
  choose false false last = last

  less : ∀ {n} → Buffer n → Buffer n → Bool
  less empty empty = false
  less (xs ▹ x) (ys ▹ y) = choose (less xs ys) (less ys xs) (raw x < raw y)

  tie : ∀ x y → (x < y) ≡ false → (y < x) ≡ false → x ≡ y
  tie zero zero p q = refl
  tie (suc x) (suc y) p q rewrite tie x y p q = refl

  equal-offset : ∀ a x y → (a + x < a + y) ≡ (x < y)
  equal-offset zero x y = refl
  equal-offset (suc a) x y = equal-offset a x y

  compare-last : ∀ u v x y → (x < base) ≡ true → (y < base) ≡ true →
    (u * base + x < v * base + y) ≡ choose (u < v) (v < u) (x < y)
  compare-last u v x y bx by with u < v in p | v < u in q
  ... | true | _ = widen _ (v * base) y (append-bound u v x p bx)
  ... | false | true = nonnegative (u * base + x) (v * base + y)
    (widen (v * base + y) (u * base) x (append-bound v u y q by))
  ... | false | false rewrite tie u v p q = equal-offset (v * base) x y

  order : ∀ {n} (xs ys : Buffer n) → (decode xs < decode ys) ≡ less xs ys
  order empty empty = refl
  order (xs ▹ x) (ys ▹ y) with
    compare-last (decode xs) (decode ys) (raw x) (raw y) (bounded x) (bounded y)
  ... | cmp rewrite order xs ys | order ys xs = cmp

  sub : ∀ {n} (xs ys : Buffer n) → Nat
  sub xs ys with less ys xs
  ... | true = decode (output (subtract xs ys false))
  ... | false = 0

  sub-correct : ∀ {n} (xs ys : Buffer n) → sub xs ys ≡ decode xs - decode ys
  sub-correct xs ys with less ys xs | order ys xs
  ... | true | cmp = exact-result (subtract xs ys false) (nonnegative (decode xs) (decode ys) cmp)
  ... | false | cmp = reverse (saturated (decode xs) (decode ys) cmp)

  -- Connect both loops in a restoring division step. In contrast to
  -- public subtraction, equality with the divisor sets a quotient bit.
  open Division using (Bits; _▻_; capacity; scan; State; pair; shift; step)
  open State using (quotient; remainder)

  select : ∀ {n} → Nat → Buffer n → Buffer n → State
  select q xs ys with less xs ys
  ... | true = pair (shift q false) (decode xs)
  ... | false = pair (shift q true) (decode (output (subtract xs ys false)))

  arithmetic : Nat → Nat → Nat → Bool → State
  arithmetic q r d true = pair (shift q false) r
  arithmetic q r d false = pair (shift q true) (r - d)

  select-correct : ∀ {n} q (xs ys : Buffer n) →
    select q xs ys ≡ arithmetic q (decode xs) (decode ys) (decode xs < decode ys)
  select-correct q xs ys with less xs ys | order xs ys
  ... | true | cmp rewrite cmp = refl
  ... | false | cmp rewrite exact-result (subtract xs ys false) cmp | cmp = refl

  as-step : ∀ d s b → arithmetic (quotient s) (shift (remainder s) b) d
    (shift (remainder s) b < d) ≡ step d s b
  as-step d (pair q r) b with shift r b < d
  ... | true = refl
  ... | false = refl

  stored-value : ∀ {n v} (p : Pass n v) x →
    result p ≡ just x → decode (Pass.output p) ≡ x
  stored-value (pass false zs eq) ._ refl = refl

  division-step : ∀ {n} (xs ys : Buffer n) d (prefix : Bits) b extra →
    decode xs ≡ remainder (scan (suc d) prefix) → decode ys ≡ suc d →
    limit n ≡ capacity (prefix ▻ b) + extra →
    select (quotient (scan (suc d) prefix)) (Pass.output (run xs b)) ys ≡
      scan (suc d) (prefix ▻ b)
  division-step xs ys d prefix b extra stored divisor space
    rewrite select-correct (quotient (scan (suc d) prefix)) (Pass.output (run xs b)) ys
          | stored-value (run xs b) _ (division-pass xs d prefix b extra stored space)
          | divisor = as-step (suc d) (scan (suc d) prefix) b

module ByteSubtraction where
  open Limbs 256 using (Digit; digit; empty; _▹_; decode; spill)
  open Subtraction 256 using
    (Difference; difference; subtract-digit; weight; Result; subtract)
  open Result using (output)

  -- Both operands in nat128.ml occupy sixteen bytes. The first borrow
  -- is clear before the least significant byte is visited.
  word : ∀ (xs ys : Bytes.Word) → Result 16 (decode xs) (decode ys)
  word xs ys = subtract xs ys false

  -- 0x0100 - 0x0001 borrows across a byte and clears the final bit.
  across : decode (output (subtract (empty ▹ digit 1 refl ▹ digit 0 refl)
                                   (empty ▹ digit 0 refl ▹ digit 1 refl) false)) ≡ 255
  across = refl

  -- A maximum subtrahend plus an incoming borrow costs a full byte.
  full : Difference.borrow (subtract-digit (digit 0 refl) (digit 255 refl) true) ≡ true
  full = refl

  -- put uses land 255 even when the signed temporary is negative.
  -- Its unsigned register value v then differs from x - d by a
  -- multiple of 256. Keep this as d + v = k + x to avoid truncation.
  open Digit using (raw; bounded)
  open Register using (Word; value; land; mask; lsr; partition; low-fits; unique; Same; cancel)
  open Division using (swap; assoc; distribute)
  open Bytes using (bit)

  wrapped : ∀ a x d z v k → a + x ≡ d + z → d + v ≡ k + x → a + v ≡ k + z
  wrapped a x d z v k balance stored = cancel d (a + v) (k + z) aligned
    where
    aligned : d + (a + v) ≡ d + (k + z)
    aligned rewrite swap d a v | stored | swap a k x | balance | swap k d z = refl

  masked : ∀ {n} (w : Word n) q c z →
    spill c 256 + value w ≡ q * 256 + raw z →
    value (land w (mask 8 n)) ≡ raw z
  masked {n} w q c z eq =
    Same.low (unique 256 (bit c + value (lsr 8 w)) (value (land w (mask 8 n)))
      q (raw z) (low-fits 8 w) (bounded z) split-eq)
    where
    split-eq : (bit c + value (lsr 8 w)) * 256 + value (land w (mask 8 n)) ≡
      q * 256 + raw z
    split-eq rewrite distribute (bit c) (value (lsr 8 w)) 256 | weight c
      | assoc (spill c 256) (value (lsr 8 w) * 256) (value (land w (mask 8 n)))
      | partition 8 w = eq

  write-back : ∀ {n} (w : Word n) q x y b →
    (bit b + raw y) + value w ≡ q * 256 + raw x →
    value (land w (mask 8 n)) ≡ raw (Difference.low (subtract-digit x y b))
  write-back w q x y b stored with subtract-digit x y b
  ... | difference c z eq = masked w q c z
    (wrapped (spill c 256) (raw x) (bit b + raw y) (raw z) (value w) (q * 256) eq stored)

  -- In two's complement, a negative result in an 8+n bit register
  -- wraps by 2^(8+n), which is a multiple of 256.
  open Register using (power)

  wrap-weight : ∀ n → power (8 + n) ≡ power n * 256
  wrap-weight zero = refl
  wrap-weight (suc n)
    rewrite Division.double (power (8 + n)) | wrap-weight n | Division.double (power n)
          | distribute (power n) (power n) 256 = refl

  negative-write-back : ∀ n (w : Word (8 + n)) x y b →
    (bit b + raw y) + value w ≡ power (8 + n) + raw x →
    value (land w (mask 8 (8 + n))) ≡ raw (Difference.low (subtract-digit x y b))
  negative-write-back n w x y b stored rewrite wrap-weight n =
    write-back w (power n) x y b stored

-- Add big-endian digits from right to left, as in add. The incoming
-- carry, both digits, and the outgoing carry satisfy the same balance
-- equation as in subtraction with the roles of the two sides swapped.
module Addition (base : Nat) where
  open Limbs base using
    (Digit; digit; Buffer; empty; _▹_; decode; limit; spill; reverse; chain;
     extend; widen; Pass; pass; result; checked-pass)
  open Digit using (raw; bounded)
  open Bytes using (bit)
  open Subtraction base using (comm; propagate)
  open Division using (restore; subtract-once; +-suc)

  -- A carry below two bases: the incoming carry is a single bit.
  carry-bound : ∀ b x y k → (x < k) ≡ true → (y < k) ≡ true →
    ((bit b + x) + y < k + k) ≡ true
  carry-bound false x zero k hx hy rewrite Register.+-zero x = widen x k k hx
  carry-bound true x zero (suc k) hx hy
    rewrite Register.+-zero x | comm k (suc k) = widen x (suc k) k hx
  carry-bound false zero (suc y) k hx hy = widen (suc y) k k hy
  carry-bound true zero (suc y) (suc k) hx hy
    rewrite comm k (suc k) = widen (suc y) (suc k) k hy
  carry-bound false (suc x) (suc y) (suc k) hx hy
    rewrite +-suc x y | +-suc k k = carry-bound false x y k hx hy
  carry-bound true (suc x) (suc y) (suc k) hx hy
    rewrite +-suc (suc x) y | +-suc k k = carry-bound true x y k hx hy

  record Sum (v : Nat) : Set where
    constructor sum
    field
      carry : Bool
      low : Digit
      equation : spill carry base + raw low ≡ v

  -- Subtract one base exactly when the temporary does not fit a digit.
  add-digit : ∀ x y b → Sum ((bit b + raw x) + raw y)
  add-digit (digit x hx) (digit y hy) b with (bit b + x) + y < base in cmp
  ... | true = sum false (digit ((bit b + x) + y) cmp) refl
  ... | false = sum true
    (digit ((bit b + x) + y - base)
      (subtract-once _ base base cmp (carry-bound b x y base hx hy)))
    (restore _ base cmp)

  -- Low-digit carry c becomes the incoming bit of the prefix. The final
  -- carry t is weighted by the entire buffer capacity.
  add : ∀ {n} (xs ys : Buffer n) b → Pass n ((bit b + decode xs) + decode ys)
  add empty empty false = pass false empty refl
  add empty empty true = pass true empty refl
  add {suc n} (xs ▹ x) (ys ▹ y) b with add-digit x y b
  ... | sum c z low with add xs ys c
  ...   | pass t zs high = pass t (zs ▹ z) (chain
    (reverse (propagate c b (decode xs) (decode ys) (raw z) (raw x) (raw y) low))
    (extend n t ((bit c + decode xs) + decode ys) (decode zs) (raw z) high))

  -- add returns Some exactly for a sum below the capacity, and then the
  -- output encodes the exact sum.
  add-correct : ∀ {n} (xs ys : Buffer n) →
    result (add xs ys false) ≡ checked (limit n) (decode xs + decode ys)
  add-correct xs ys = checked-pass (add xs ys false)

module ByteAddition where
  open Limbs 256 using (Digit; digit; empty; _▹_; decode; spill; chain; result; Pass)
  open Addition 256 using (Sum; sum; add-digit; carry-bound; add; add-correct)
  open Digit using (raw; bounded)
  open Register using (Word; value; land; mask; lsr; partition; low-fits; unique; Same; carry-weight)
  open Bytes using (bit)

  -- Both operands in nat128.ml occupy sixteen bytes and the first carry
  -- is clear. add-correct then gives checked addition below 2^128. The
  -- instance is stated as a Pass so that no closed 2^128 is computed:
  -- ag2o bounds Nat literals below 2^128.
  word : ∀ (xs ys : Bytes.Word) → Pass 16 (decode xs + decode ys)
  word xs ys = add xs ys false

  -- The temporary v = digit x + digit y + carry is at most 511, so
  -- carry <- v lsr 8 is a single bit.
  temporary : ∀ x y b → ((bit b + raw x) + raw y < 512) ≡ true
  temporary x y b = carry-bound b (raw x) (raw y) 256 (bounded x) (bounded y)

  -- put writes v land 255 and the loop keeps v lsr 8. In any register
  -- holding v, these are the low digit and carry of add-digit.
  write-back : ∀ {n} (w : Word n) x y b → value w ≡ (bit b + raw x) + raw y →
    Same (value (lsr 8 w)) (value (land w (mask 8 n)))
      (bit (Sum.carry (add-digit x y b))) (raw (Sum.low (add-digit x y b)))
  write-back {n} w x y b stored with add-digit x y b
  ... | sum c z eq = unique 256 (value (lsr 8 w)) (value (land w (mask 8 n)))
    (bit c) (raw z) (low-fits 8 w) (bounded z)
    (chain (partition 8 w) (chain stored arithmetic))
    where
    arithmetic : (bit b + raw x) + raw y ≡ bit c * 256 + raw z
    arithmetic rewrite Limbs.reverse 256 (carry-weight c) = Limbs.reverse 256 eq

  -- 0x00ff + 0x0001 carries into the high byte; 0xff + 0x01 overflows.
  across : result (add (empty ▹ digit 0 refl ▹ digit 255 refl)
                       (empty ▹ digit 0 refl ▹ digit 1 refl) false) ≡ just 256
  across = refl

  overflows : result (add (empty ▹ digit 255 refl) (empty ▹ digit 1 refl) false) ≡ nothing
  overflows = refl

-- Multiply by a radix and add a digit, as multiply_add does for any
-- radix, with a natural-number carry. of_digits applies it once per
-- digit and returns None when the final carry is not zero.
module Scaling (b : Nat) where
  open import Agda.Builtin.List using (List; []; _∷_)
  open Limbs (suc b) using
    (Digit; digit; Buffer; empty; _▹_; decode; limit; reverse; chain;
     bounded-buffer; beyond)
  open Digit using (raw)
  open Division using (assoc; swap; distribute; restore; loosen; +-suc)
  open Register using (+-zero; *-one)

  base : Nat
  base = suc b

  flip : {A : Set} {x y : A} → x ≡ y → y ≡ x
  flip refl = refl

  *-zero : ∀ x → x * 0 ≡ 0
  *-zero zero = refl
  *-zero (suc x) = *-zero x

  *-suc : ∀ x y → x * suc y ≡ x + x * y
  *-suc zero y = refl
  *-suc (suc x) y rewrite *-suc x y | swap y x (x * y) = refl

  *-comm : ∀ x y → x * y ≡ y * x
  *-comm zero y = reverse (*-zero y)
  *-comm (suc x) y rewrite *-suc y x | *-comm x y = refl

  *-assoc : ∀ x y z → (x * y) * z ≡ x * (y * z)
  *-assoc zero y z = refl
  *-assoc (suc x) y z rewrite distribute y (x * y) z | *-assoc x y z = refl

  -- (x * k) * r ≡ (x * r) * k
  *-right : ∀ x k r → (x * k) * r ≡ (x * r) * k
  *-right x k r rewrite *-assoc x k r | *-comm k r | reverse (*-assoc x r k) = refl

  -- Divide by the base with repeated subtraction. The fuel bounds the
  -- number of subtractions by the value itself.
  record Quotient (v : Nat) : Set where
    constructor quotient
    field
      high : Nat
      low : Digit
      equation : v ≡ high * base + raw low

  self : ∀ v → (v < suc v) ≡ true
  self zero = refl
  self (suc v) = self v

  quot : ∀ fuel v → (v < fuel) ≡ true → Quotient v
  quot (suc fuel) v h with v < base in cmp
  ... | true = quotient 0 (digit v cmp) refl
  ... | false with quot fuel (v - base) (shrink v b fuel h cmp)
    where
    shrink : ∀ v b f → (v < suc f) ≡ true → (v < suc b) ≡ false → (v - suc b < f) ≡ true
    shrink (suc v) zero f h c = h
    shrink (suc v) (suc b) f h c = shrink v b f (loosen v f h) c
  ...   | quotient q z eq = quotient (suc q) z
    (chain (reverse (restore v base cmp))
      (chain (Limbs.chain (suc b) refl (cong-base eq)) (reverse (assoc base (q * base) (raw z)))))
    where
    cong-base : ∀ {x y} → x ≡ y → base + x ≡ base + y
    cong-base refl = refl

  split : ∀ v → Quotient v
  split v = quot (suc v) v (self v)

  record Scaled (n v : Nat) : Set where
    constructor scaled
    field
      carry : Nat
      output : Buffer n
      conservation : v ≡ carry * limit n + decode output

  -- One iteration keeps v land 255 and passes v lsr 8 to the next digit.
  scale : ∀ {n} (xs : Buffer n) r c → Scaled n (decode xs * r + c)
  scale empty r c = scaled c empty (reverse (chain (+-zero (c * 1)) (*-one c)))
  scale {suc n} (xs ▹ x) r c with split (raw x * r + c)
  ... | quotient q z eq with scale xs r q
  ...   | scaled t zs p = scaled t (zs ▹ z) step
    where
    step : (decode xs * base + raw x) * r + c ≡ t * (limit n * base) + (decode zs * base + raw z)
    step rewrite distribute (decode xs * base) (raw x) r
               | assoc ((decode xs * base) * r) (raw x * r) c
               | eq
               | *-right (decode xs) base r
               | reverse (assoc ((decode xs * r) * base) (q * base) (raw z))
               | reverse (distribute (decode xs * r) q base)
               | p
               | distribute (t * limit n) (decode zs) base
               | *-assoc t (limit n) base
               | assoc (t * (limit n * base)) (decode zs * base) (raw z) = refl

  -- multiply_add returns carry = 0. That answer is exactly whether the
  -- product and digit fit the buffer.
  fits : ∀ {n v} → Scaled n v → Maybe Nat
  fits (scaled zero ys _) = just (decode ys)
  fits (scaled (suc t) ys _) = nothing

  fits-checked : ∀ {n v} (s : Scaled n v) → fits s ≡ checked (limit n) v
  fits-checked {n} (scaled zero ys refl)
    rewrite exact (limit n) (decode ys) (bounded-buffer ys) = refl
  fits-checked {n} (scaled (suc t) ys refl)
    rewrite assoc (limit n) (t * limit n) (decode ys)
          | overflow (limit n) (limit n + (t * limit n + decode ys))
              (beyond (limit n) (t * limit n + decode ys)) = refl

  -- of_digits over the digit values, most significant first. Character
  -- decoding, underscores and the radix range check come before this.
  horner : Nat → Nat → List Nat → Nat
  horner r acc [] = acc
  horner r acc (d ∷ ds) = horner r (acc * r + d) ds

  of-digits : ∀ {n} → Buffer n → Nat → List Nat → Maybe Nat
  of-digits acc r [] = just (decode acc)
  of-digits acc r (d ∷ ds) with scale acc r d
  ... | scaled zero ys _ = of-digits ys r ds
  ... | scaled (suc t) ys _ = nothing

  -- With a positive radix the accumulator never shrinks, so an overflow
  -- in a prefix means the whole numeral overflows.
  stays-above : ∀ v k L → (v < L) ≡ false → (v + k < L) ≡ false
  stays-above v k zero h = refl
  stays-above (suc v) k (suc L) h = stays-above v k L h

  grows : ∀ r v d ds L → (v < L) ≡ false → (horner (suc r) v (d ∷ ds) < L) ≡ false
  grows r v d [] L h rewrite *-suc v r | assoc v (v * r) d = stays-above v (v * r + d) L h
  grows r v d (d' ∷ ds) L h =
    grows r (v * suc r + d) d' ds L (grows r v d [] L h)

  of-digits-correct : ∀ {n} (acc : Buffer n) r ds →
    of-digits acc (suc r) ds ≡ checked (limit n) (horner (suc r) (decode acc) ds)
  of-digits-correct {n} acc r [] = flip (exact (limit n) (decode acc) (bounded-buffer acc))
  of-digits-correct {n} acc r (d ∷ ds) with scale acc (suc r) d
  ... | scaled zero ys p rewrite p = of-digits-correct ys r ds
  ... | scaled (suc t) ys p = flip (overflow (limit n) _ (above ds))
    where
    total : (decode acc * suc r + d < limit n) ≡ false
    total rewrite p | assoc (limit n) (t * limit n) (decode ys) =
      beyond (limit n) (t * limit n + decode ys)
    above : ∀ ds → (horner (suc r) (decode acc * suc r + d) ds < limit n) ≡ false
    above [] = total
    above (d' ∷ ds') = grows r (decode acc * suc r + d) d' ds' (limit n) total

module ByteScaling where
  open import Agda.Builtin.List using (List; []; _∷_)
  open Limbs 256 using (Buffer; digit; empty; _▹_; decode)
  open Scaling 255 using (Scaled; scale; of-digits)

  -- Every radix that of_digits admits is positive, so of-digits-correct
  -- gives checked Horner evaluation below 2^128 for sixteen bytes. As in
  -- ByteAddition.word, the instance avoids a closed 2^128.
  word : ∀ (acc : Buffer 16) r c → Scaled 16 (decode acc * r + c)
  word acc r c = scale acc r c

  -- Decimal 256 in two bytes carries out of the low byte; in one byte
  -- the final carry is set and of_digits returns None.
  two-bytes : of-digits (empty ▹ digit 0 refl ▹ digit 0 refl) 10 (2 ∷ 5 ∷ 6 ∷ []) ≡ just 256
  two-bytes = refl

  one-byte : of-digits (empty ▹ digit 0 refl) 10 (2 ∷ 5 ∷ 6 ∷ []) ≡ nothing
  one-byte = refl
