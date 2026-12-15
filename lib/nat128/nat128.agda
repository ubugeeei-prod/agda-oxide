{-# OPTIONS --safe --without-K #-}
module nat128 where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _<_)

open import nat128_limbs public
  using ( checked; exact; overflow; module Division; module Limbs; module Bytes
        ; module Register )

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
