{-# OPTIONS --safe --without-K #-}
module synth where

-- A model of the bookkeeping in synth.ml. `deepen` raises the cost bound
-- by ten up to `max_cost`; `record` keeps one candidate per text, with the
-- cost the round spent on it. Texts are numbers here.
--
-- The proofs show that every bound the search uses is at most `max_cost`,
-- that a recorded cost is at most the bound of its round, and that the
-- recorded texts stay distinct, and that no recursive call is offered
-- without a smaller variable. They do not cover the components, the
-- unification that prunes them, or the step budget.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _∈_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

------------------------------------------------------------------------
-- Bounds

min : Nat → Nat → Nat
min zero n = zero
min (suc m) zero = zero
min (suc m) (suc n) = suc (min m n)

min-≤-left : ∀ m n → min m n ≤ m
min-≤-left zero n = z≤n
min-≤-left (suc m) zero = z≤n
min-≤-left (suc m) (suc n) = s≤s (min-≤-left m n)

min-≤-right : ∀ m n → min m n ≤ n
min-≤-right zero n = z≤n
min-≤-right (suc m) zero = z≤n
min-≤-right (suc m) (suc n) = s≤s (min-≤-right m n)

-- The bounds of `rounds` deepening rounds after `limit`, as `deepen`
-- computes them: min max_cost (limit + 10).
data All (P : Nat → Set) : List Nat → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

bounds : (max-cost limit rounds : Nat) → List Nat
bounds max-cost limit zero = []
bounds max-cost limit (suc rounds) =
  limit ∷ bounds max-cost (min max-cost (limit + 10)) rounds

bounds-within : ∀ max-cost limit rounds → limit ≤ max-cost →
                All (λ bound → bound ≤ max-cost) (bounds max-cost limit rounds)
bounds-within max-cost limit zero below = []
bounds-within max-cost limit (suc rounds) below =
  below ∷ bounds-within max-cost (min max-cost (limit + 10)) rounds
            (min-≤-left max-cost (limit + 10))

first-bound-within : ∀ max-cost rounds →
                     All (λ bound → bound ≤ max-cost) (bounds max-cost (min max-cost 10) rounds)
first-bound-within max-cost rounds =
  bounds-within max-cost (min max-cost 10) rounds (min-≤-left max-cost 10)

-- A recorded cost is the round's bound less what remains of it.
monus-≤ : ∀ limit remaining → limit - remaining ≤ limit
monus-≤ zero zero = z≤n
monus-≤ zero (suc remaining) = z≤n
monus-≤ (suc limit) zero = ≤-refl (suc limit)
monus-≤ (suc limit) (suc remaining) = step (monus-≤ limit remaining)
  where
    step : ∀ {m n} → m ≤ n → m ≤ suc n
    step z≤n = z≤n
    step (s≤s below) = s≤s (step below)

------------------------------------------------------------------------
-- Distinct texts

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Distinct : List Nat → Set where
  []  : Distinct []
  _∷_ : ∀ {x xs} → ¬ (x ∈ xs) → Distinct xs → Distinct (x ∷ xs)

member : Nat → List Nat → Bool
member x [] = false
member x (y ∷ ys) with x == y
... | true = true
... | false = member x ys

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

true≢false : true ≡ false → ⊥
true≢false ()

==-refl : ∀ x → (x == x) ≡ true
==-refl zero = refl
==-refl (suc x) = ==-refl x

absent : ∀ x ys → member x ys ≡ false → ¬ (x ∈ ys)
absent x [] result ()
absent x (y ∷ ys) result inside with x == y in equal
absent x (y ∷ ys) () inside | true
absent x (x ∷ ys) result here | false =
  true≢false (trans (sym (==-refl x)) equal)
absent x (y ∷ ys) result (there inside) | false = absent x ys result inside

-- `record` adds a text only when it is not already found.
record′ : Nat → List Nat → List Nat
record-with : Nat → List Nat → Bool → List Nat

record′ x found = record-with x found (member x found)
record-with x found true = found
record-with x found false = x ∷ found

distinct-record : ∀ x found → Distinct found → Distinct (record′ x found)
distinct-record-with : ∀ x found (seen : Bool) → member x found ≡ seen →
                       Distinct found → Distinct (record-with x found seen)

distinct-record x found distinct =
  distinct-record-with x found (member x found) refl distinct

distinct-record-with x found true seen distinct = distinct
distinct-record-with x found false seen distinct = absent x found seen ∷ distinct

records : List Nat → List Nat → List Nat
records [] found = found
records (x ∷ xs) found = records xs (record′ x found)

distinct-records : ∀ texts found → Distinct found → Distinct (records texts found)
distinct-records [] found distinct = distinct
distinct-records (x ∷ xs) found distinct =
  distinct-records xs (record′ x found) (distinct-record x found distinct)

------------------------------------------------------------------------
-- Recursive calls

-- `decreasing` in synth.ml: a call of a definition being checked is
-- offered only when one of its arguments, after unification, is a smaller
-- variable. Arguments and smaller variables are levels here.
any-smaller : List Nat → List Nat → Bool
any-smaller-with : Nat → List Nat → List Nat → Bool → Bool

any-smaller [] smaller = false
any-smaller (argument ∷ arguments) smaller =
  any-smaller-with argument arguments smaller (member argument smaller)

any-smaller-with argument arguments smaller true = true
any-smaller-with argument arguments smaller false = any-smaller arguments smaller

-- Without smaller variables, no recursive call is offered.
no-smaller : ∀ arguments → any-smaller arguments [] ≡ false
no-smaller [] = refl
no-smaller (argument ∷ arguments) = no-smaller arguments
