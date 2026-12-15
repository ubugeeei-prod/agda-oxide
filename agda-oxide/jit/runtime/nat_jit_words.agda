{-# OPTIONS --safe --without-K #-}

module nat_jit_words where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

open import nat_jit_plan
  using
    (Trace; result; guard; Outcome; represented; overflow; reference; execute;
    preservation; Args; empty; push; Registers; select; merge; merge-zero;
    merge-suc; predecessor; LoopOutcome; stopped; exhausted)
open import nat_jit_emit
  using
    (AtMost; none; more; add-zero; shift)
open import nat_jit_budget
  using
    (Run; end; paid; outcome; remaining; spent; accounted)
open import nat_jit_stride
  using
    (associate)
open import nat_jit_schedule
  using
    (bad-seed; module LiveIndex)

-- Booleans are the words 0 and 1 (decision 1317). The split that tests
-- a natural selects its first arm on 0, so on a Boolean word it takes the
-- arm of false. Both words fit any range check.
module BooleanWords where
  boolean-word : B.Bool → N.Nat
  boolean-word B.false = 0
  boolean-word B.true = 1

  chosen : {A : Set} → B.Bool → A → A → A
  chosen B.false f _ = f
  chosen B.true _ t = t

  selects : {A : Set} (b : B.Bool) (f t : A) →
    E._≡_ (select (boolean-word b) f t) (chosen b f t)
  selects B.false _ _ = E.refl
  selects B.true _ _ = E.refl

  in-range : (b : B.Bool) (limit : N.Nat) →
    E._≡_ (N._<_ (N.suc limit) (boolean-word b)) B.false
  in-range B.false _ = E.refl
  in-range B.true _ = E.refl

  -- Merging two register pairs on a Boolean word keeps the selected
  -- failure flag and value, as for a natural split.
  merges : (b : B.Bool) (z s : Registers) →
    E._≡_ (merge (boolean-word b) z s) (chosen b z s)
  merges B.false z s = merge-zero z s
  merges B.true z s = merge-suc 0 z s

-- A small record is a tuple of words during lowering (decision 1322).
-- A split whose arms return records selects each word on the same test.
-- That selects the whole tuple of the chosen arm.
module RecordWords where
  data SameLength : Args → Args → Set where
    no-fields : SameLength empty empty
    one-field : {x y : N.Nat} {xs ys : Args} →
      SameLength xs ys → SameLength (push x xs) (push y ys)

  fieldwise : N.Nat → Args → Args → Args
  fieldwise n (push x xs) (push y ys) = push (select n x y) (fieldwise n xs ys)
  fieldwise _ _ _ = empty

  merged-fields : (n : N.Nat) {xs ys : Args} → SameLength xs ys →
    E._≡_ (fieldwise n xs ys) (select n xs ys)
  merged-fields N.zero no-fields = E.refl
  merged-fields (N.suc _) no-fields = E.refl
  merged-fields N.zero (one-field same) rewrite merged-fields N.zero same = E.refl
  merged-fields (N.suc n) (one-field same)
    rewrite merged-fields (N.suc n) same = E.refl

  -- A projection of a constructed tuple reads the field without code.
  nth : N.Nat → Args → N.Nat
  nth _ empty = 0
  nth N.zero (push x _) = x
  nth (N.suc i) (push _ xs) = nth i xs

  project : (n : N.Nat) {xs ys : Args} (i : N.Nat) → SameLength xs ys →
    E._≡_ (nth i (fieldwise n xs ys)) (select n (nth i xs) (nth i ys))
  project n i same rewrite merged-fields n same with n
  ... | N.zero = E.refl
  ... | N.suc _ = E.refl

-- An enumeration constructor with ordinal o is the odd word 2o + 1
-- (decision 1338). The case chain tests one word at a time with the
-- builtin equality, which holds exactly for the same ordinal. A heap
-- offset is even, so it never equals a constructor word.
module EnumerationWords where
  enumeration-word : N.Nat → N.Nat
  enumeration-word o = N.suc (N._+_ o o)

  tests-ordinal : (a b : N.Nat) →
    E._≡_ (N._==_ (enumeration-word a) (enumeration-word b)) (N._==_ a b)
  tests-ordinal N.zero N.zero = E.refl
  tests-ordinal N.zero (N.suc b) = E.refl
  tests-ordinal (N.suc a) N.zero = E.refl
  tests-ordinal (N.suc a) (N.suc b)
    rewrite shift a a | shift b b = tests-ordinal a b

  even-word : N.Nat → N.Nat
  even-word k = N._+_ k k

  odd-even : (o k : N.Nat) →
    E._≡_ (N._==_ (enumeration-word o) (even-word k)) B.false
  odd-even N.zero N.zero = E.refl
  odd-even N.zero (N.suc k) rewrite shift k k = E.refl
  odd-even (N.suc o) N.zero = E.refl
  odd-even (N.suc o) (N.suc k) rewrite shift o o | shift k k = odd-even o k

-- A successor arm binds k with suc k equal to its scrutinee. A live
-- step binds its index with a successor at most the input. Reading
-- that operand for a source suc k drops a check that cannot fail.
module ExactSuccessor where
  checked : N.Nat → N.Nat → Trace
  checked limit k = guard B.false (N._<_ limit (N.suc k)) (result (N.suc k))

  reuse : {k n limit : N.Nat} → AtMost (N.suc k) n → AtMost n limit →
    E._≡_ (reference (checked limit k)) (represented (N.suc k))
  reuse fits bound rewrite LiveIndex.no-overflow fits bound = E.refl

  exact : (n : N.Nat) → AtMost n n
  exact N.zero = none
  exact (N.suc n) = more (exact n)

  scrutinee : (k limit : N.Nat) → AtMost (N.suc k) limit →
    E._≡_ (reference (checked limit (predecessor (N.suc k))))
          (represented (N.suc k))
  scrutinee k _ bound = reuse (exact (N.suc k)) bound

  -- The rolling step reads suc k and suc (suc k) from its two indices.
  rolling : (left k limit : N.Nat) →
    AtMost (N.suc (N._+_ (N.suc left) k)) limit →
    E._≡_ (reference (checked limit (N.suc k))) (represented (N.suc (N.suc k)))
  rolling left k limit bound with LiveIndex.rolling-recent left k
  ... | LiveIndex.both-fit _ second = reuse second bound

-- Division by a literal. The checker verifies the defining equations of
-- div-helper and mod-helper. The machine divides by suc m and returns a
-- Euclidean quotient and remainder. With n ∸ j = suc r both helpers run
-- j + 1 steps to reach r at the divisor and then count whole divisors.
module Division (quotient remainder : N.Nat → N.Nat → N.Nat)
  (euclid : (r m : N.Nat) →
    E._≡_ (N._+_ (N._*_ (quotient r (N.suc m)) (N.suc m))
                 (remainder r (N.suc m))) r)
  (below : (r m : N.Nat) → AtMost (remainder r (N.suc m)) m) where

  transport : (P : N.Nat → Set) {x y : N.Nat} → E._≡_ x y → P x → P y
  transport _ E.refl p = p

  div-stays : (k m n j : N.Nat) → AtMost n j →
    E._≡_ (N.div-helper k m n j) k
  div-stays _ _ _ _ none = E.refl
  div-stays k m (N.suc n) (N.suc j) (more fits) = div-stays k m n j fits

  div-skip : (k m j r : N.Nat) →
    E._≡_ (N.div-helper k m (N.suc (N._+_ j r)) j)
          (N.div-helper (N.suc k) m r m)
  div-skip _ _ N.zero _ = E.refl
  div-skip k m (N.suc j) r = div-skip k m j r

  -- Each whole divisor adds one to the accumulator.
  div-whole : (k m q r : N.Nat) → AtMost r m →
    E._≡_ (N.div-helper k m (N._+_ (N._*_ q (N.suc m)) r) m) (N._+_ k q)
  div-whole k m N.zero r fits rewrite add-zero k = div-stays k m r m fits
  div-whole k m (N.suc q) r fits
    rewrite associate m (N._*_ q (N.suc m)) r
          | div-skip k m m (N._+_ (N._*_ q (N.suc m)) r)
          | shift k q = div-whole (N.suc k) m q r fits

  mod-stays : (k m n j : N.Nat) → AtMost n j →
    E._≡_ (N.mod-helper k m n j) (N._+_ k n)
  mod-stays k _ _ _ none rewrite add-zero k = E.refl
  mod-stays k m (N.suc n) (N.suc j) (more fits)
    rewrite shift k n = mod-stays (N.suc k) m n j fits

  mod-skip : (k m j r : N.Nat) →
    E._≡_ (N.mod-helper k m (N.suc (N._+_ j r)) j) (N.mod-helper 0 m r m)
  mod-skip _ _ N.zero _ = E.refl
  mod-skip k m (N.suc j) r = mod-skip (N.suc k) m j r

  mod-whole : (m q r : N.Nat) → AtMost r m →
    E._≡_ (N.mod-helper 0 m (N._+_ (N._*_ q (N.suc m)) r) m) r
  mod-whole m N.zero r fits = mod-stays 0 m r m fits
  mod-whole m (N.suc q) r fits
    rewrite associate m (N._*_ q (N.suc m)) r
          | mod-skip 0 m m (N._+_ (N._*_ q (N.suc m)) r) = mod-whole m q r fits

  -- With j = m the lowering divides n directly. The remainder form also
  -- needs a zero accumulator.
  div-direct : (k m n : N.Nat) →
    E._≡_ (N.div-helper k m n m) (N._+_ k (quotient n (N.suc m)))
  div-direct k m n =
    transport (λ x → E._≡_ (N.div-helper k m x m) (N._+_ k (quotient n (N.suc m))))
      (euclid n m)
      (div-whole k m (quotient n (N.suc m)) (remainder n (N.suc m)) (below n m))

  mod-direct : (m n : N.Nat) →
    E._≡_ (N.mod-helper 0 m n m) (remainder n (N.suc m))
  mod-direct m n =
    transport (λ x → E._≡_ (N.mod-helper 0 m x m) (remainder n (N.suc m)))
      (euclid n m)
      (mod-whole m (quotient n (N.suc m)) (remainder n (N.suc m)) (below n m))

  -- The general lowering splits on t = n ∸ j and divides t − 1.
  div-lowered : (k m n j : N.Nat) → N.Nat
  div-lowered k m n j =
    select (N._-_ n j) k
      (N._+_ k (N.suc (quotient (predecessor (N._-_ n j)) (N.suc m))))

  mod-lowered : (k m n j : N.Nat) → N.Nat
  mod-lowered k m n j =
    select (N._-_ n j) (N._+_ k n)
      (remainder (predecessor (N._-_ n j)) (N.suc m))

  div-split : (k m n j : N.Nat) →
    E._≡_ (N.div-helper k m n j) (div-lowered k m n j)
  div-split k m N.zero N.zero = E.refl
  div-split k m N.zero (N.suc j) = E.refl
  div-split k m (N.suc n) N.zero rewrite shift k (quotient n (N.suc m)) =
    div-direct (N.suc k) m n
  div-split k m (N.suc n) (N.suc j) = div-split k m n j

  mod-split : (k m n j : N.Nat) →
    E._≡_ (N.mod-helper k m n j) (mod-lowered k m n j)
  mod-split k m N.zero N.zero rewrite add-zero k = E.refl
  mod-split k m N.zero (N.suc j) rewrite add-zero k = E.refl
  mod-split k m (N.suc n) N.zero = mod-direct m n
  mod-split k m (N.suc n) (N.suc j)
    rewrite shift k n = mod-split (N.suc k) m n j

  -- The quotient never exceeds its dividend, so its successor is an
  -- index sum below the input. Only the addition of k needs a check.
  widen : {a b : N.Nat} (c : N.Nat) → AtMost a b → AtMost a (N._+_ c b)
  widen {b = b} N.zero fits = fits
  widen (N.suc c) fits = step (widen c fits)
    where
      step : {a b : N.Nat} → AtMost a b → AtMost a (N.suc b)
      step none = none
      step (more fits) = more (step fits)

  counted : (m q r : N.Nat) → AtMost q (N._+_ (N._*_ q (N.suc m)) r)
  counted _ N.zero _ = none
  counted m (N.suc q) r rewrite associate m (N._*_ q (N.suc m)) r =
    more (widen m (counted m q r))

  quotient-fits : (r m : N.Nat) → AtMost (quotient r (N.suc m)) r
  quotient-fits r m =
    transport (AtMost (quotient r (N.suc m))) (euclid r m)
      (counted m (quotient r (N.suc m)) (remainder r (N.suc m)))

-- A unary primitive recursion returns a record of two natural words.
-- Each field reads the same previous answer. One backedge installs both.
module RecordFold (base₀ base₁ : Trace)
                  (field₀ field₁ : N.Nat → N.Nat → N.Nat → Trace) where
  data Answer : Set where
    fields : N.Nat → N.Nat → Answer
    fault timeout-hit : Answer

  combine : Outcome → Outcome → Answer
  combine overflow _ = fault
  combine (represented _) overflow = fault
  combine (represented x) (represented y) = fields x y

  step : N.Nat → Answer → Answer
  step k (fields x y) =
    combine (reference (field₀ k x y)) (reference (field₁ k x y))
  step _ fault = fault
  step _ timeout-hit = timeout-hit

  source : N.Nat → Answer
  source N.zero = combine (reference base₀) (reference base₁)
  source (N.suc k) = step k (source k)

  -- Both projections refer to the old words, even if the first
  -- computation changes the word consumed by the second computation.
  update : N.Nat → Answer → Answer
  update k (fields x y) =
    let old = push x (push y empty)
        a = RecordWords.nth 0 old
        b = RecordWords.nth 1 old
    in combine (execute B.false (field₀ k a b)) (execute B.false (field₁ k a b))
  update _ fault = fault
  update _ timeout-hit = timeout-hit

  simultaneous : (k : N.Nat) (old : Answer) → E._≡_ (update k old) (step k old)
  simultaneous k (fields x y)
    rewrite preservation (field₀ k x y) | preservation (field₁ k x y) = E.refl
  simultaneous _ fault = E.refl
  simultaneous _ timeout-hit = E.refl

  -- The first slot carries the shared status and budget. The second
  -- slot is observable only on successful return.
  record SlotsOut (fuel : N.Nat) : Set where
    constructor slots
    field
      first : Run fuel
      second : N.Nat

  encode : {fuel : N.Nat} → Answer → SlotsOut fuel
  encode (fields x y) = slots (end (stopped (represented x))) y
  encode fault = slots (end (stopped overflow)) 0
  encode timeout-hit = slots (end exhausted) 0

  decode : LoopOutcome → N.Nat → Answer
  decode (stopped (represented x)) y = fields x y
  decode (stopped overflow) _ = fault
  decode exhausted _ = timeout-hit

  read : {fuel : N.Nat} → SlotsOut fuel → Answer
  read r = decode (outcome (SlotsOut.first r)) (SlotsOut.second r)

  round-trip : (fuel : N.Nat) (s : Answer) → E._≡_ (read (encode {fuel} s)) s
  round-trip _ (fields _ _) = E.refl
  round-trip _ fault = E.refl
  round-trip _ timeout-hit = E.refl

  pay : {fuel : N.Nat} → SlotsOut fuel → SlotsOut (N.suc fuel)
  pay r = slots (paid (SlotsOut.first r)) (SlotsOut.second r)

  last : Answer → Answer
  last fault = fault
  last _ = timeout-hit

  roll : (fuel left k : N.Nat) → Answer → SlotsOut fuel
  roll _ N.zero _ old = encode old
  roll N.zero (N.suc _) k old = encode (last (update k old))
  roll (N.suc fuel) (N.suc left) k old with update k old
  ... | fault = encode fault
  ... | timeout-hit = encode timeout-hit
  ... | fields x y = pay (roll fuel left (N.suc k) (fields x y))

  seed : Answer
  seed = combine (execute B.false base₀) (execute B.false base₁)

  run : (fuel n : N.Nat) → SlotsOut fuel
  run fuel n = roll fuel n N.zero seed

  stopped-early : (fuel left k : N.Nat) (s : Answer) → E._≡_ (last s) s →
    E._≡_ (read (roll fuel left k s)) s
  stopped-early fuel N.zero _ s _ = round-trip fuel s
  stopped-early _ (N.suc _) _ (fields _ _) ()
  stopped-early N.zero (N.suc _) _ fault _ = E.refl
  stopped-early (N.suc _) (N.suc _) _ fault _ = E.refl
  stopped-early N.zero (N.suc _) _ timeout-hit _ = E.refl
  stopped-early (N.suc _) (N.suc _) _ timeout-hit _ = E.refl

  reenter : (fuel left k : N.Nat) (old : Answer) →
    E._≡_ (read (roll (N.suc fuel) (N.suc left) k old))
           (read (roll fuel left (N.suc k) (step k old)))
  reenter fuel left k old rewrite simultaneous k old with step k old
  ... | fault rewrite stopped-early fuel left (N.suc k) fault E.refl = E.refl
  ... | timeout-hit
    rewrite stopped-early fuel left (N.suc k) timeout-hit E.refl = E.refl
  ... | fields x y = E.refl

  agrees : (fuel left k : N.Nat) → AtMost left fuel →
    E._≡_ (read (roll fuel left k (source k))) (source (N._+_ k left))
  agrees fuel N.zero k none rewrite add-zero k = round-trip fuel (source k)
  agrees (N.suc fuel) (N.suc left) k (more fits)
    rewrite reenter fuel left k (source k) | shift k left =
    agrees fuel left (N.suc k) fits

  preserves : (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (read (run fuel n)) (source n)
  preserves fuel n fits rewrite preservation base₀ | preservation base₁ =
    agrees fuel n N.zero fits

  -- The attempt after the final paid step can still fail in either field.
  short-at : (fuel left k : N.Nat) → AtMost (N.suc fuel) left →
    E._≡_ (read (roll fuel left k (source k)))
           (last (source (N._+_ k (N.suc fuel))))
  short-at N.zero (N.suc _) k (more _)
    rewrite round-trip 0 (last (update k (source k))) | simultaneous k (source k)
          | shift k N.zero | add-zero k = E.refl
  short-at (N.suc fuel) (N.suc left) k (more less)
    rewrite reenter fuel left k (source k) | shift k (N.suc fuel) =
    short-at fuel left (N.suc k) less

  short : (fuel n : N.Nat) → AtMost (N.suc fuel) n →
    E._≡_ (read (run fuel n)) (last (source (N.suc fuel)))
  short fuel n less rewrite preservation base₀ | preservation base₁ =
    short-at fuel n N.zero less

  roll-cost : (fuel left k x y : N.Nat) (old : Answer) →
    E._≡_ (read (roll fuel left k old)) (fields x y) →
    E._≡_ (spent (SlotsOut.first (roll fuel left k old))) left
  roll-cost _ N.zero _ _ _ (fields _ _) _ = E.refl
  roll-cost _ N.zero _ _ _ fault ()
  roll-cost _ N.zero _ _ _ timeout-hit ()
  roll-cost N.zero (N.suc _) k _ _ old ok with update k old | ok
  ... | fields _ _ | ()
  ... | fault | ()
  ... | timeout-hit | ()
  roll-cost (N.suc fuel) (N.suc left) k x y old ok with update k old | ok
  ... | fault | ()
  ... | timeout-hit | ()
  ... | fields a b | good
    rewrite roll-cost fuel left (N.suc k) x y (fields a b) good = E.refl

  cost : (fuel n x y : N.Nat) →
    E._≡_ (read (run fuel n)) (fields x y) →
    E._≡_ (spent (SlotsOut.first (run fuel n))) n
  cost fuel n x y ok =
    roll-cost fuel n N.zero x y seed ok

  shared : (fuel n : N.Nat) →
    let r = SlotsOut.first (run fuel n) in
    E._≡_ (N._+_ (spent r) (remaining r)) fuel
  shared fuel n = accounted (SlotsOut.first (run fuel n))

-- An in-place update of the first word would incorrectly return (3, 3).
swaps-once : E._≡_
  (RecordFold.run (result 2) (result 3)
    (λ _ x y → result y) (λ _ x y → result x) 1 1)
  (RecordFold.slots (paid (end (stopped (represented 3)))) 2)
swaps-once = E.refl

-- A fault in only the second computation wins over a zero budget.
second-overflows : E._≡_
  (RecordFold.run (result 2) (result 3)
    (λ _ x y → result y) (λ _ x y → bad-seed) 0 1)
  (RecordFold.slots (end (stopped overflow)) 0)
second-overflows = E.refl
