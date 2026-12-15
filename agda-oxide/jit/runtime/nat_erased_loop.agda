{-# OPTIONS --safe --without-K #-}

module nat_erased_loop where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import nat_erased_state using (+-suc)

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
