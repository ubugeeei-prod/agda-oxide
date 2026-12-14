{-# OPTIONS --safe --without-K #-}

module nat_erased where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)

------------------------------------------------------------------------
-- Constructor words and cells

-- A constructor without retained fields is the odd word 2·tag + 1. One
-- with fields is the byte offset of an arena cell, a multiple of 8. A
-- case reads the low bit first, so the two never meet.

odd : Nat → Bool
odd zero = false
odd (suc zero) = true
odd (suc (suc n)) = odd n

+-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
+-suc zero b = refl
+-suc (suc a) b rewrite +-suc a b = refl

double-even : (n : Nat) → odd (n + n) ≡ false
double-even zero = refl
double-even (suc n) rewrite +-suc n n = double-even n

tag-word : Nat → Nat
tag-word tag = suc (tag + tag)

flip : ∀ {n} → odd n ≡ false → odd (suc n) ≡ true
flip {zero} refl = refl
flip {suc zero} ()
flip {suc (suc n)} p = flip {n} p

tag-odd : (tag : Nat) → odd (tag-word tag) ≡ true
tag-odd tag = flip {tag + tag} (double-even tag)

double : Nat → Nat
double n = n + n

-- The offset of the k-th 8-byte word.
offset : Nat → Nat
offset k = double (double (double k))

cell-even : (k : Nat) → odd (offset k) ≡ false
cell-even k = double-even (double (double k))

------------------------------------------------------------------------
-- A successor arm reuses its scrutinee

-- The predecessor bound by a successor arm is n ∸ 1 for a positive n, so
-- the successor of that predecessor is n itself and needs no range check.

reuse : (n : Nat) → suc (suc n - 1) ≡ suc n
reuse n = refl

------------------------------------------------------------------------
-- A selector evaluates both branches

-- The erased IR's If evaluates only the chosen branch. The HIR front end
-- reads a selector as a strict call, so a failure in the discarded
-- argument still rejects the input. The erased front end keeps that
-- contract: it evaluates both branches, then selects a word.

data Outcome : Set where
  value : Nat → Outcome
  overflow : Outcome

lazy : Bool → Outcome → Outcome → Outcome
lazy true t _ = t
lazy false _ f = f

strict : Bool → Outcome → Outcome → Outcome
strict _ overflow _ = overflow
strict _ (value _) overflow = overflow
strict c (value t) (value f) = lazy c (value t) (value f)

-- Where both branches succeed, the strict selection is the lazy one.
strict-agrees : (c : Bool) (t f : Nat) →
  strict c (value t) (value f) ≡ lazy c (value t) (value f)
strict-agrees c t f = refl

-- A failure in either branch fails the selection, whichever is chosen.
strict-left : (c : Bool) (f : Outcome) → strict c overflow f ≡ overflow
strict-left c f = refl

strict-right : (c : Bool) (t : Nat) →
  strict c (value t) overflow ≡ overflow
strict-right c t = refl

------------------------------------------------------------------------
-- A record result leaves a loop body as its first word

-- On a backedge the body yields the repeat marker -1. Opposite a record
-- result, the marker takes the record's first word and the others are 0,
-- so the loop tests only that word. Here a record is a nonempty list of
-- words.

data Words : Set where
  one : Nat → Words
  more : Nat → Words → Words

first : Words → Nat
first (one w) = w
first (more w _) = w

zeros : Words → Words
zeros (one _) = one 0
zeros (more _ ws) = more 0 (zeros ws)

shaped : Words → Nat → Words
shaped (one _) marker = one marker
shaped (more _ rest) marker = more marker (zeros rest)

marker-first : (template : Words) (marker : Nat) →
  first (shaped template marker) ≡ marker
marker-first (one _) marker = refl
marker-first (more _ _) marker = refl

------------------------------------------------------------------------
-- A one-seed fold computes the recursion bottom up

-- A primitive recursion f 0 = z and f (suc k) = s k (f k), with every
-- other parameter unchanged, becomes a loop over the remaining depth, the
-- index and the answer f index. Each step computes the next answer from
-- the index and the previous answer, so after n steps from the seed the
-- answer is f n.

recursion : Nat → (Nat → Nat → Nat) → Nat → Nat
recursion z s zero = z
recursion z s (suc k) = s k (recursion z s k)

iterate : (Nat → Nat → Nat) → Nat → Nat → Nat → Nat
iterate s zero index answer = answer
iterate s (suc rest) index answer = iterate s rest (suc index) (s index answer)

trans : {a b c : Nat} → a ≡ b → b ≡ c → a ≡ c
trans refl q = q

cong : {a b : Nat} (f : Nat → Nat) → a ≡ b → f a ≡ f b
cong f refl = refl

fold-step : (z : Nat) (s : Nat → Nat → Nat) (rest index : Nat) →
  iterate s rest index (recursion z s index) ≡ recursion z s (rest + index)
fold-step z s zero index = refl
fold-step z s (suc rest) index =
  trans (fold-step z s rest (suc index)) (cong (recursion z s) (+-suc rest index))

right-zero : (m : Nat) → m + zero ≡ m
right-zero zero = refl
right-zero (suc m) = cong suc (right-zero m)

fold-correct : (z : Nat) (s : Nat → Nat → Nat) (n : Nat) →
  iterate s n zero z ≡ recursion z s n
fold-correct z s n =
  trans (fold-step z s n zero) (cong (recursion z s) (right-zero n))
