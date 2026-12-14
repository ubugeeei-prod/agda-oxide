{-# OPTIONS --safe --without-K #-}

module navigation where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the navigation index: occurrences are byte spans of the checked
-- source, and a lookup returns the innermost span containing a byte. The
-- implementation finds it through a binary search and a parent chain over
-- nested spans; navigation_test.ml compares it with a linear search like the
-- one specified here. This model does not prove that implementation.

record Span : Set where
  constructor span
  field
    start : Nat
    length : Nat

open Span using (start; length)

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ _ = false

not : Bool → Bool
not true = false
not false = true

-- start ≤ o < start + length, with Agda's Boolean comparisons.
contains : Span → Nat → Bool
contains s o = not (o < start s) ∧ (o < start s + length s)

-- A span the index keeps: nonempty and within a source of n bytes.
within : Nat → Span → Bool
within n s = (0 < length s) ∧ not (n < start s + length s)

filter : (Span → Bool) → List Span → List Span
filter p [] = []
filter p (s ∷ ss) with p s
... | true = s ∷ filter p ss
... | false = filter p ss

data All (p : Span → Bool) : List Span → Set where
  [] : All p []
  _∷_ : ∀ {s ss} → p s ≡ true → All p ss → All p (s ∷ ss)

-- Every kept span lies within the source.
kept-within : ∀ n ss → All (within n) (filter (within n) ss)
kept-within n [] = []
kept-within n (s ∷ ss) with within n s in w
... | true = w ∷ kept-within n ss
... | false = kept-within n ss

-- The innermost containing span: a later span replaces the best one so far
-- only when it is strictly shorter.
choose : Nat → Span → Maybe Span → Maybe Span
choose o s nothing with contains s o
... | true = just s
... | false = nothing
choose o s (just b) with contains s o ∧ (length s < length b)
... | true = just s
... | false = just b

innermost : Nat → List Span → Maybe Span
innermost o [] = nothing
innermost o (s ∷ ss) = choose o s (innermost o ss)

data _∈_ (s : Span) : List Span → Set where
  here : ∀ {ss} → s ∈ (s ∷ ss)
  there : ∀ {t ss} → s ∈ ss → s ∈ (t ∷ ss)

∧-left : ∀ a b → (a ∧ b) ≡ true → a ≡ true
∧-left true b _ = refl

∧-right : ∀ a b → (a ∧ b) ≡ true → b ≡ true
∧-right true b p = p

∧-false : ∀ a b → a ≡ true → (a ∧ b) ≡ false → b ≡ false
∧-false true b refl p = p

contradiction : ∀ {A : Set} {b} → b ≡ true → b ≡ false → A
contradiction refl ()

irreflexive : ∀ n → (n < n) ≡ false
irreflexive zero = refl
irreflexive (suc n) = irreflexive n

-- If a ≮ b and c < b, then a ≮ c: a span no shorter than the best one is
-- no shorter than a strictly shorter replacement.
not-shorter : ∀ a b c → (a < b) ≡ false → (c < b) ≡ true → (a < c) ≡ false
not-shorter a b zero _ _ = refl
not-shorter a zero (suc c) _ ()
not-shorter zero (suc b) (suc c) () _
not-shorter (suc a) (suc b) (suc c) p q = not-shorter a b c p q

data Answer (o : Nat) (ss : List Span) : Maybe Span → Set where
  none :
    (∀ {t} → t ∈ ss → contains t o ≡ false) → Answer o ss nothing
  found :
    ∀ {r} → r ∈ ss → contains r o ≡ true →
    (∀ {t} → t ∈ ss → contains t o ≡ true → (length t < length r) ≡ false) →
    Answer o ss (just r)

-- The lookup finds nothing only when no span contains the byte. What it
-- returns contains the byte, is one of the spans, and no containing span is
-- strictly shorter.
lookup-innermost : ∀ o ss → Answer o ss (innermost o ss)
lookup-innermost o [] = none (λ ())
lookup-innermost o (s ∷ ss) with innermost o ss | lookup-innermost o ss
... | nothing | none absent with contains s o in c
...   | true = found here c shortest
  where
    shortest : ∀ {t} → t ∈ (s ∷ ss) → contains t o ≡ true →
      (length t < length s) ≡ false
    shortest here _ = irreflexive (length s)
    shortest (there t∈) t-c = contradiction t-c (absent t∈)
...   | false = none outside
  where
    outside : ∀ {t} → t ∈ (s ∷ ss) → contains t o ≡ false
    outside here = c
    outside (there t∈) = absent t∈
lookup-innermost o (s ∷ ss) | just b | found b∈ b-c b-short
  with contains s o ∧ (length s < length b) in choice
... | true = found here (∧-left _ _ choice) shortest
  where
    shortest : ∀ {t} → t ∈ (s ∷ ss) → contains t o ≡ true →
      (length t < length s) ≡ false
    shortest here _ = irreflexive (length s)
    shortest {t} (there t∈) t-c =
      not-shorter (length t) (length b) (length s) (b-short t∈ t-c)
        (∧-right (contains s o) _ choice)
... | false = found (there b∈) b-c shortest
  where
    shortest : ∀ {t} → t ∈ (s ∷ ss) → contains t o ≡ true →
      (length t < length b) ≡ false
    shortest here t-c = ∧-false (contains s o) _ t-c choice
    shortest (there t∈) t-c = b-short t∈ t-c
