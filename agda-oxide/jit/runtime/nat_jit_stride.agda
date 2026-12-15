{-# OPTIONS --safe --without-K #-}

module nat_jit_stride where

import Agda.Builtin.Bool as B
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E

open import nat_jit_plan
  using
    (Trace; result; Outcome; represented; overflow; reference; either; Args;
    empty; push; collect; predecessor; stopped; exhausted)
open import nat_jit_emit
  using
    (Step; apply-step; recursive; timeout; bottom-up; AtMost; none; more;
    add-zero; shift; bottom-up-preserves; bottom-up-short)
open import nat_jit_budget
  using
    (Run; end; paid; outcome; spent; Stage; meter-fold; fold-outcome;
    fold-cost; fold-exhausted)

-- At each reachable step the subtraction is exact.
recover : (a n : N.Nat) → E._≡_ (N._-_ (N._+_ a n) n) a
recover a N.zero rewrite add-zero a = E.refl
recover a (N.suc n) rewrite shift a n = recover a n

associate : (a x y : N.Nat) →
  E._≡_ (N._+_ (N._+_ a x) y) (N._+_ a (N._+_ x y))
associate N.zero _ _ = E.refl
associate (N.suc a) x y rewrite associate a x y = E.refl

-- The fixed stride may occur on either side of the source addition.
swap-sum : (x y : N.Nat) → E._≡_ (N._+_ x y) (N._+_ y x)
swap-sum x N.zero = add-zero x
swap-sum x (N.suc y) rewrite shift x y | swap-sum x y = E.refl

zero-distance : (n : N.Nat) → E._≡_ (N._*_ n 0) N.zero
zero-distance N.zero = E.refl
zero-distance (N.suc n) = zero-distance n

-- The stride is fixed for a call but may be zero at runtime.
-- At the bottom the seed receives a + n * stride. On return k rises
-- from zero while the parameter drops by the stride at each step.
-- Seed and body have no inner calls.
module RuntimeStride (d limit : N.Nat) (seed : N.Nat → Trace)
                     (body : N.Nat → Step) where
  stride : N.Nat
  stride = d

  distance : N.Nat → N.Nat
  distance n = N._*_ n stride

  position : N.Nat → N.Nat → N.Nat
  position a n = N._+_ a (distance n)

  source : N.Nat → N.Nat → Outcome
  source a N.zero = reference (seed a)
  source a (N.suc k) = apply-step (body a) k (source (N._+_ a stride) k)

  stationary : (a n : N.Nat) → E._≡_ d N.zero → E._≡_ (position a n) a
  stationary a n is-zero rewrite is-zero | zero-distance n = add-zero a

  left-source : N.Nat → N.Nat → Outcome
  left-source a N.zero = reference (seed a)
  left-source a (N.suc k) =
    apply-step (body a) k (left-source (N._+_ stride a) k)

  left-agrees : (a n : N.Nat) → E._≡_ (left-source a n) (source a n)
  left-agrees _ N.zero = E.refl
  left-agrees a (N.suc k)
    rewrite swap-sum stride a | left-agrees (N._+_ a stride) k = E.refl

  update : N.Nat → Step
  update top k = body (N._-_ top (distance (N.suc k))) k

  unwind : (a k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (position a (N.suc k))) k x)
           (apply-step (body a) k x)
  unwind _ _ overflow = E.refl
  unwind a k (represented _) rewrite recover a (distance (N.suc k)) = E.refl

  reversal : (a n : N.Nat) →
    E._≡_ (recursive (seed (position a n)) (update (position a n)) n) (source a n)
  reversal a N.zero rewrite add-zero a = E.refl
  reversal a (N.suc k) with reversal (N._+_ a stride) k
  ... | ih rewrite associate a stride (distance k) | ih =
    unwind a k (source (N._+_ a stride) k)

  -- Check the mathematical terminal sum before entering the fold.
  -- The sum also bounds its product, as proved below.
  start : (fuel n top : N.Nat) → B.Bool → Run fuel
  start _ _ _ B.true = end (stopped overflow)
  start fuel n top B.false =
    meter-fold (update top) fuel n N.zero (collect B.false (seed top))

  run : (fuel a n : N.Nat) → Run fuel
  run fuel a n = let top = position a n in start fuel n top (N._<_ limit top)

  in-range : (x y : N.Nat) → AtMost x y → E._≡_ (N._<_ y x) B.false
  in-range N.zero _ none = E.refl
  in-range (N.suc x) (N.suc y) (more le) = in-range x y le

  too-high : (x y : N.Nat) → AtMost (N.suc y) x → E._≡_ (N._<_ y x) B.true
  too-high (N.suc _) N.zero (more _) = E.refl
  too-high (N.suc x) (N.suc y) (more gt) = too-high x y gt

  overflow-first : (fuel a n : N.Nat) → AtMost (N.suc limit) (position a n) →
    E._≡_ (run fuel a n) (end (stopped overflow))
  overflow-first fuel a n gt rewrite too-high (position a n) limit gt = E.refl

  initialized : (fuel a n : N.Nat) → AtMost (position a n) limit →
    E._≡_ (outcome (run fuel a n))
           (bottom-up (seed (position a n)) (update (position a n)) fuel n)
  initialized fuel a n fits rewrite in-range (position a n) limit fits =
    fold-outcome (update (position a n)) fuel n N.zero
                 (collect B.false (seed (position a n)))

  preserves : (fuel a n : N.Nat) → AtMost (position a n) limit → AtMost n fuel →
    E._≡_ (outcome (run fuel a n)) (stopped (source a n))
  preserves fuel a n fits enough
    rewrite initialized fuel a n fits
          | bottom-up-preserves (seed (position a n)) (update (position a n))
                                fuel n enough
          | reversal a n = E.refl

  cost : (fuel a n y : N.Nat) →
    E._≡_ (outcome (run fuel a n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel a n)) n
  cost fuel a n y ok with N._<_ limit (position a n) | ok
  ... | B.true | ()
  ... | B.false | good =
    fold-cost (update (position a n)) fuel n N.zero
              (collect B.false (seed (position a n))) y good

  commute : (a x y : N.Nat) →
    E._≡_ (N._+_ a (N._+_ x y)) (N._+_ x (N._+_ a y))
  commute _ N.zero _ = E.refl
  commute a (N.suc x) y rewrite shift a (N._+_ x y) | commute a x y = E.refl

  split : (a n k : N.Nat) → AtMost k n →
    E._≡_ (position (position a (N._-_ n k)) k) (position a n)
  split a n N.zero none = add-zero (position a n)
  split a (N.suc n) (N.suc k) (more le)
    rewrite commute (position a (N._-_ n k)) stride (distance k)
          | split a n k le | commute a stride (distance n) = E.refl

  -- On a selected iteration take j = k + 1. The product subtracted
  -- from the terminal sum fits the same limit and cannot borrow.
  reconstruct : (a n j : N.Nat) → AtMost j n →
    E._≡_ (N._-_ (position a n) (distance j)) (position a (N._-_ n j))
  reconstruct a n j le with recover (position a (N._-_ n j)) (distance j)
  ... | exact rewrite split a n j le = exact

  weaken : {x y : N.Nat} → AtMost x y → AtMost x (N.suc y)
  weaken none = none
  weaken (more le) = more (weaken le)

  reflexive : (x : N.Nat) → AtMost x x
  reflexive N.zero = none
  reflexive (N.suc x) = more (reflexive x)

  transitive : {x y z : N.Nat} → AtMost x y → AtMost y z → AtMost x z
  transitive none _ = none
  transitive (more xy) (more yz) = more (transitive xy yz)

  summand : (a x : N.Nat) → AtMost x (N._+_ a x)
  summand N.zero x = reflexive x
  summand (N.suc a) x = weaken (summand a x)

  no-borrow : (a n j : N.Nat) → AtMost j n → AtMost (distance j) (position a n)
  no-borrow a n j le with summand (position a (N._-_ n j)) (distance j)
  ... | fits rewrite split a n j le = fits

  product-fits : (a n j : N.Nat) → AtMost j n → AtMost (position a n) limit →
    AtMost (distance j) limit
  product-fits a n j le fits = transitive (no-borrow a n j le) fits

  product-overflow : (fuel a n : N.Nat) → AtMost (N.suc limit) (distance n) →
    E._≡_ (run fuel a n) (end (stopped overflow))
  product-overflow fuel a n gt =
    overflow-first fuel a n (transitive gt (summand a (distance n)))

  -- A passing terminal sum guard suffices for every selected product.
  accepted : (x y : N.Nat) → E._≡_ (N._<_ y x) B.false → AtMost x y
  accepted N.zero _ _ = none
  accepted (N.suc _) N.zero ()
  accepted (N.suc x) (N.suc y) ok = more (accepted x y ok)

  selected-product : (a n j : N.Nat) → AtMost j n →
    E._≡_ (N._<_ limit (position a n)) B.false →
    E._≡_ (N._<_ limit (distance j)) B.false
  selected-product a n j le ok =
    in-range (distance j) limit
      (product-fits a n j le (accepted (position a n) limit ok))

  -- Checking both the product and sum gives the same overflow flag
  -- as the terminal sum in run, even when the stride is zero.
  terminal-guards : (a n : N.Nat) →
    let high = N._<_ limit (position a n) in
    E._≡_ (either (N._<_ limit (distance n)) high) high
  terminal-guards a n with N._<_ limit (position a n) in ok
  ... | B.false rewrite selected-product a n n (reflexive n) ok = E.refl
  ... | B.true with N._<_ limit (distance n)
  ...   | B.false = E.refl
  ...   | B.true = E.refl

  -- With short fuel the last attempted body is at k = fuel. Its
  -- overflow takes priority over exhaustion, just as in a plain fold.
  prefix : (a n k : N.Nat) → AtMost k n →
    E._≡_ (recursive (seed (position a n)) (update (position a n)) k)
           (source (position a (N._-_ n k)) k)
  prefix a n k le with reversal (position a (N._-_ n k)) k
  ... | agrees rewrite split a n k le = agrees

  short : (fuel a n : N.Nat) → AtMost (position a n) limit →
    AtMost (N.suc fuel) n →
    E._≡_ (outcome (run fuel a n))
           (timeout (source (position a (N._-_ n (N.suc fuel))) (N.suc fuel)))
  short fuel a n fits less
    rewrite initialized fuel a n fits
          | bottom-up-short (seed (position a n)) (update (position a n))
                            fuel n less
          | prefix a n (N.suc fuel) less = E.refl

  exhausted-cost : (fuel a n : N.Nat) →
    E._≡_ (outcome (run fuel a n)) exhausted →
    E._≡_ (spent (run fuel a n)) fuel
  exhausted-cost fuel a n bad with N._<_ limit (position a n) | bad
  ... | B.true | ()
  ... | B.false | timed-out =
    fold-exhausted (update (position a n)) fuel n N.zero
                   (collect B.false (seed (position a n))) timed-out

-- A unit stride needs no multiplication.
unit-distance : (n : N.Nat) → E._≡_ (N._*_ n 1) n
unit-distance N.zero = E.refl
unit-distance (N.suc n) rewrite unit-distance n = E.refl

module Strided (extra : N.Nat) = RuntimeStride (N.suc extra)
module Reversed = Strided N.zero

-- At the bound, seed 7 returns through parameters 4 and 1.
three-apart : E._≡_
  (Strided.run 2 7 result (λ a k x → result (N._+_ (N._-_ x a) k)) 2 1 2)
  (paid (paid (end (stopped (represented 3)))))
three-apart = E.refl

-- Bundle each parameter with its own stride. A fixed parameter uses
-- zero. The compiler checks terminal values before starting this fold.
data Slots : Set where
  done : Slots
  slot : N.Nat → N.Nat → Slots → Slots

values : Slots → Args
values done = empty
values (slot a _ xs) = push a (values xs)

next-call : Slots → Slots
next-call done = done
next-call (slot a d xs) = slot (N._+_ a d) d (next-call xs)

terminal : Slots → N.Nat → Slots
terminal done _ = done
terminal (slot a d xs) n = slot (N._+_ a (N._*_ n d)) d (terminal xs n)

rewind : Slots → N.Nat → Args
rewind done _ = empty
rewind (slot a d xs) n = push (N._-_ a (N._*_ n d)) (rewind xs n)

at-seed : (xs : Slots) → E._≡_ (terminal xs N.zero) xs
at-seed done = E.refl
at-seed (slot a d xs) rewrite add-zero a | at-seed xs = E.refl

same-end : (xs : Slots) (k : N.Nat) →
  E._≡_ (terminal (next-call xs) k) (terminal xs (N.suc k))
same-end done _ = E.refl
same-end (slot a d xs) k
  rewrite associate a d (N._*_ k d) | same-end xs k = E.refl

restore : (xs : Slots) (n : N.Nat) →
  E._≡_ (rewind (terminal xs n) n) (values xs)
restore done _ = E.refl
restore (slot a d xs) n
  rewrite recover a (N._*_ n d) | restore xs n = E.refl

-- A body can read and combine all the saved arguments at once.
module Mixed (seed : Args → Trace) (body : Args → Step) where
  source : Slots → N.Nat → Outcome
  source xs N.zero = reference (seed (values xs))
  source xs (N.suc k) = apply-step (body (values xs)) k (source (next-call xs) k)

  update : Slots → Step
  update top k = body (rewind top (N.suc k)) k

  unwind : (xs : Slots) (k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (terminal xs (N.suc k))) k x)
           (apply-step (body (values xs)) k x)
  unwind _ _ overflow = E.refl
  unwind xs k (represented _) rewrite restore xs (N.suc k) = E.refl

  reversal : (xs : Slots) (n : N.Nat) →
    let top = terminal xs n in
    E._≡_ (recursive (seed (values top)) (update top) n) (source xs n)
  reversal xs N.zero rewrite at-seed xs = E.refl
  reversal xs (N.suc k) with reversal (next-call xs) k
  ... | ih rewrite same-end xs k | ih = unwind xs k (source (next-call xs) k)

  run : (top : Slots) (fuel n : N.Nat) → Run fuel
  run top fuel n =
    meter-fold (update top) fuel n N.zero (collect B.false (seed (values top)))

  preserves : (xs : Slots) (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (outcome (run (terminal xs n) fuel n)) (stopped (source xs n))
  preserves xs fuel n enough
    rewrite fold-outcome (update (terminal xs n)) fuel n N.zero
              (collect B.false (seed (values (terminal xs n))))
          | bottom-up-preserves (seed (values (terminal xs n)))
                                (update (terminal xs n)) fuel n enough
          | reversal xs n = E.refl

  cost : (top : Slots) (fuel n y : N.Nat) →
    E._≡_ (outcome (run top fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run top fuel n)) n
  cost top fuel n y ok =
    fold-cost (update top) fuel n N.zero (collect B.false (seed (values top))) y ok

  -- Skip the outer calls that a short budget cannot reach. The last
  -- attempted step can still report overflow before exhaustion.
  descend : Slots → N.Nat → Slots
  descend xs N.zero = xs
  descend xs (N.suc skip) = descend (next-call xs) skip

  suffix-end : (xs : Slots) (skip k : N.Nat) →
    E._≡_ (terminal (descend xs skip) k) (terminal xs (N._+_ skip k))
  suffix-end xs N.zero k = E.refl
  suffix-end xs (N.suc skip) k
    rewrite suffix-end (next-call xs) skip k | same-end xs (N._+_ skip k) = E.refl

  rejoin-count : (n k : N.Nat) → AtMost k n → E._≡_ (N._+_ (N._-_ n k) k) n
  rejoin-count n N.zero none = add-zero n
  rejoin-count (N.suc n) (N.suc k) (more le)
    rewrite shift (N._-_ n k) k | rejoin-count n k le = E.refl

  prefix : (xs : Slots) (n k : N.Nat) → AtMost k n →
    let top = terminal xs n in
    E._≡_ (recursive (seed (values top)) (update top) k)
           (source (descend xs (N._-_ n k)) k)
  prefix xs n k le with reversal (descend xs (N._-_ n k)) k
  ... | ih rewrite suffix-end xs (N._-_ n k) k | rejoin-count n k le = ih

  short : (xs : Slots) (fuel n : N.Nat) → AtMost (N.suc fuel) n →
    E._≡_ (outcome (run (terminal xs n) fuel n))
           (timeout (source (descend xs (N._-_ n (N.suc fuel))) (N.suc fuel)))
  short xs fuel n less
    rewrite fold-outcome (update (terminal xs n)) fuel n N.zero
              (collect B.false (seed (values (terminal xs n))))
          | bottom-up-short (seed (values (terminal xs n)))
                            (update (terminal xs n)) fuel n less
          | prefix xs n (N.suc fuel) less = E.refl

  exhausted-cost : (top : Slots) (fuel n : N.Nat) →
    E._≡_ (outcome (run top fuel n)) exhausted →
    E._≡_ (spent (run top fuel n)) fuel
  exhausted-cost top fuel n bad =
    fold-exhausted (update top) fuel n N.zero (collect B.false (seed (values top))) bad

-- A fixed argument between two changing ones stays in place.
mixed-slots : Slots
mixed-slots = slot 2 3 (slot 1 0 (slot 4 6 done))

mixed-return : E._≡_ (rewind (terminal mixed-slots 5) 3)
                      (push 8 (push 1 (push 16 empty)))
mixed-return = E.refl

-- The middle argument supplies d to both neighbours. The last slot
-- advances by one independently of the runtime stride.
shared-slots : N.Nat → N.Nat → N.Nat → N.Nat → Slots
shared-slots a d b c = slot a d (slot d 0 (slot b d (slot c 1 done)))

shared-next : (a d b c : N.Nat) →
  E._≡_ (next-call (shared-slots a d b c))
         (shared-slots (N._+_ a d) d (N._+_ d b) (N._+_ c 1))
shared-next a d b c rewrite add-zero d | swap-sum b d = E.refl

shared-zero : (a b c n : N.Nat) →
  E._≡_ (terminal (shared-slots a 0 b c) n) (shared-slots a 0 b (N._+_ c n))
shared-zero a b c n
  rewrite zero-distance n | add-zero a | add-zero b | unit-distance n = E.refl

shared-return : E._≡_ (rewind (terminal (shared-slots 1 3 4 2) 5) 3)
                       (push 7 (push 3 (push 10 (push 4 empty))))
shared-return = E.refl

-- Saturating subtraction cannot distinguish an oversized product from
-- the largest representable value. Only the minuend must fit.
cap : N.Nat → N.Nat → N.Nat
cap N.zero _ = N.zero
cap (N.suc _) N.zero = N.zero
cap (N.suc limit) (N.suc x) = N.suc (cap limit x)

cap-fits : (limit x : N.Nat) → AtMost (cap limit x) limit
cap-fits N.zero _ = none
cap-fits (N.suc _) N.zero = none
cap-fits (N.suc limit) (N.suc x) = more (cap-fits limit x)

cap-exact : (limit x : N.Nat) → AtMost x limit → E._≡_ (cap limit x) x
cap-exact N.zero N.zero _ = E.refl
cap-exact (N.suc _) N.zero _ = E.refl
cap-exact (N.suc limit) (N.suc x) (more le) rewrite cap-exact limit x le = E.refl

capped-minus : (a limit x : N.Nat) → AtMost a limit →
  E._≡_ (N._-_ a (cap limit x)) (N._-_ a x)
capped-minus N.zero N.zero N.zero _ = E.refl
capped-minus N.zero N.zero (N.suc _) _ = E.refl
capped-minus _ (N.suc _) N.zero _ = E.refl
capped-minus N.zero (N.suc _) (N.suc _) _ = E.refl
capped-minus (N.suc a) (N.suc limit) (N.suc x) (more fits) =
  capped-minus a limit x fits

minus-sum : (a x y : N.Nat) →
  E._≡_ (N._-_ (N._-_ a x) y) (N._-_ a (N._+_ x y))
minus-sum _ N.zero _ = E.refl
minus-sum N.zero (N.suc _) N.zero = E.refl
minus-sum N.zero (N.suc _) (N.suc _) = E.refl
minus-sum (N.suc a) (N.suc x) y = minus-sum a x y

times-next : (d n : N.Nat) →
  E._≡_ (N._*_ d (N.suc n)) (N._+_ (N._*_ d n) d)
times-next N.zero _ = E.refl
times-next (N.suc d) n
  rewrite times-next d n | associate n (N._*_ d n) (N.suc d)
        | shift (N._*_ d n) d | shift n (N._+_ (N._*_ d n) d) = E.refl

-- A literal decrement and a fixed argument share this model. In
-- particular d = 0 leaves a unchanged at every depth.
module Decreasing (limit a d : N.Nat) (fits : AtMost a limit)
                  (seed : N.Nat → Trace) (body : N.Nat → Step) where
  descent : N.Nat → N.Nat
  descent N.zero = a
  descent (N.suc t) = N._-_ (descent t) d

  repeated : (t : N.Nat) → E._≡_ (descent t) (N._-_ a (N._*_ d t))
  repeated N.zero rewrite zero-distance d = E.refl
  repeated (N.suc t)
    rewrite repeated t | minus-sum a (N._*_ d t) d | times-next d t = E.refl

  position : N.Nat → N.Nat
  position t = N._-_ a (cap limit (N._*_ d t))

  reconstructed : (t : N.Nat) → E._≡_ (position t) (descent t)
  reconstructed t rewrite repeated t = capped-minus a limit (N._*_ d t) fits

  -- An oversized product sets the parameter to zero. The seed and
  -- body can still report their own arithmetic failures.
  saturated : (t : N.Nat) → AtMost limit (N._*_ d t) → E._≡_ (position t) N.zero
  saturated t high = full a limit (N._*_ d t) fits high
    where
      full : (x y z : N.Nat) → AtMost x y → AtMost y z →
        E._≡_ (N._-_ x (cap y z)) N.zero
      full _ N.zero _ none _ = E.refl
      full N.zero (N.suc _) (N.suc _) _ _ = E.refl
      full (N.suc x) (N.suc y) (N.suc z) (more xy) (more yz) = full x y z xy yz

  stationary : (t : N.Nat) → E._≡_ d N.zero → E._≡_ (position t) a
  stationary t fixed rewrite capped-minus a limit (N._*_ d t) fits | fixed = E.refl

  source : N.Nat → N.Nat → Outcome
  source x N.zero = reference (seed x)
  source x (N.suc k) = apply-step (body x) k (source (N._-_ x d) k)

  -- Read the original argument at the remaining depth. A saturated
  -- terminal value alone cannot reconstruct an earlier argument.
  update : N.Nat → Step
  update n k = body (position (predecessor (N._-_ n k))) k

  selected : (t k : N.Nat) (x : Outcome) →
    E._≡_ (apply-step (update (N._+_ (N.suc t) k)) k x)
           (apply-step (body (descent t)) k x)
  selected _ _ overflow = E.refl
  selected t k (represented _)
    rewrite recover (N.suc t) k | reconstructed t = E.refl

  -- After k completed steps there are t source calls left to unwind.
  prefix : (t k : N.Nat) →
    let n = N._+_ t k in
    E._≡_ (recursive (seed (position n)) (update n) k) (source (descent t) k)
  prefix t N.zero rewrite add-zero t | reconstructed t = E.refl
  prefix t (N.suc k) rewrite shift t k | prefix (N.suc t) k =
    selected t k (source (descent (N.suc t)) k)

  run : Stage
  run fuel n =
    meter-fold (update n) fuel n N.zero (collect B.false (seed (position n)))

  preserves : (fuel n : N.Nat) → AtMost n fuel →
    E._≡_ (outcome (run fuel n)) (stopped (source a n))
  preserves fuel n enough
    rewrite fold-outcome (update n) fuel n N.zero
              (collect B.false (seed (position n)))
          | bottom-up-preserves (seed (position n)) (update n) fuel n enough
          | prefix N.zero n = E.refl

  cost : (fuel n y : N.Nat) →
    E._≡_ (outcome (run fuel n)) (stopped (represented y)) →
    E._≡_ (spent (run fuel n)) n
  cost fuel n y ok =
    fold-cost (update n) fuel n N.zero (collect B.false (seed (position n))) y ok

-- With a = 3 and d = 2 the terminal product 4 exceeds the limit 3.
-- The seed sees zero. On the return the body reads 1 first, then 3.
saturated-return : E._≡_
  (Decreasing.run 3 3 2 (more (more (more none))) result
    (λ x k y → result (N._-_ x y)) 2 2)
  (paid (paid (end (stopped (represented 2)))))
saturated-return = E.refl
