{-# OPTIONS --safe --without-K #-}

module unify_conversion where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

-- Model the rigid-neutral branch of conversion. A distinct head makes
-- the terms different without requiring an argument judgment.
data Neutral (Spine : Set) : Set where
  rigid : Nat → Spine → Neutral Spine

compare : ∀ {Spine : Set} → (Spine → Spine → Bool) →
          Neutral Spine → Neutral Spine → Bool
compare arguments (rigid head left) (rigid other right) with head == other
... | true = arguments left right
... | false = false

same-head : (head : Nat) → (head == head) ≡ true
same-head zero = refl
same-head (suc head) = same-head head

compare-spines : ∀ {Spine : Set} (arguments : Spine → Spine → Bool)
                 (head : Nat) (left right : Spine) →
                 compare arguments (rigid head left) (rigid head right) ≡
                 arguments left right
compare-spines arguments head left right rewrite same-head head = refl

different-heads : ∀ {Spine : Set} (arguments : Spine → Spine → Bool)
                   (head other : Nat) (left right : Spine) →
                   (head == other) ≡ false →
                   compare arguments (rigid head left) (rigid other right) ≡
                   false
different-heads arguments head other left right distinct rewrite distinct =
  refl

-- A case split on a generalized parameter cannot reduce. The missing
-- final argument can still expose the same blocked call on both sides.
module Frozen where
  builder : Nat → Nat → Nat
  builder zero x = x
  builder (suc n) x = suc x

  wrapper : Nat → Nat → Nat
  wrapper n x = builder n x

  data Indexed (f : Nat → Nat) : Set where
    witness : Indexed f

  private variable
    n : Nat

  forward : Indexed (builder n) → Indexed (wrapper n)
  forward x = x

  backward : Indexed (wrapper n) → Indexed (builder n)
  backward x = x

  round-trip : (x : Indexed (builder n)) → backward (forward x) ≡ x
  round-trip x = refl

  data Needed {n : Nat} (v : Indexed (wrapper n)) : Set where
    yes : Needed v

  consume : (x : Indexed (builder n)) → Needed {n} x → Nat
  consume x p = zero

-- A literal supplies a constant candidate. It can solve a line only
-- at its two prescribed endpoints, in either comparison order.
module LiteralLine where
  data Face : Set where
    left right : Face

  constant : Nat → Face → Nat
  constant n _ = n

  boundary : Nat → Nat → Face → Nat
  boundary a b left = a
  boundary a b right = b

  agrees : ∀ {n a b} → n ≡ a → n ≡ b →
           (i : Face) → constant n i ≡ boundary a b i
  agrees p q left = p
  agrees p q right = q

  same : ∀ {a b} → (n : Nat) →
         ((i : Face) → constant n i ≡ boundary a b i) → a ≡ b
  same {a} {b} n fits with fits left | fits right
  ... | refl | refl = refl
