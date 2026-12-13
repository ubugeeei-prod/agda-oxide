{-# OPTIONS --safe --without-K #-}

module verify where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- The aggregate fails closed

data Result : Set where
  passed failed : Result

-- The aggregate passes only if every check does.
aggregate : List Result → Result
aggregate [] = passed
aggregate (failed ∷ rs) = failed
aggregate (passed ∷ rs) = aggregate rs

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- One failure anywhere fails the whole, whatever surrounds it.
failure-dominates : ∀ before after → aggregate (before ++ failed ∷ after) ≡ failed
failure-dominates [] after = refl
failure-dominates (failed ∷ before) after = refl
failure-dominates (passed ∷ before) after = failure-dominates before after

both : Result → Result → Result
both passed b = b
both failed b = failed

-- Combining independently scheduled groups yields the same verdict as a
-- single list of results. The same verdict applies to either completion order.
aggregate-groups : ∀ xs ys → aggregate (xs ++ ys) ≡ both (aggregate xs) (aggregate ys)
aggregate-groups [] ys = refl
aggregate-groups (failed ∷ xs) ys = refl
aggregate-groups (passed ∷ xs) ys = aggregate-groups xs ys

both-commutes : ∀ a b → both a b ≡ both b a
both-commutes passed passed = refl
both-commutes passed failed = refl
both-commutes failed passed = refl
both-commutes failed failed = refl

------------------------------------------------------------------------
-- The proof scheduler claims each directory once per outstanding process.

data Directory : Set where
  available checking : Directory

data Transition : Directory → Directory → Set where
  start : Transition available checking
  reap : Transition checking available

-- A second start requires reaping the current process first.
cannot-start-twice : Transition checking checking → ∀ {A : Set} → A
cannot-start-twice ()

data Workers : ℕ → ℕ → Set where
  empty : ∀ limit → Workers zero limit
  occupy : ∀ {running limit} → Workers running limit →
    Workers (suc running) (suc limit)
  reserve : ∀ {running limit} → Workers running limit →
    Workers running (suc limit)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

weaken : ∀ {m n} → m ≤ n → m ≤ suc n
weaken z≤n = z≤n
weaken (s≤s p) = s≤s (weaken p)

bounded-workers : ∀ {running limit} → Workers running limit → running ≤ limit
bounded-workers (empty limit) = z≤n
bounded-workers (occupy workers) = s≤s (bounded-workers workers)
bounded-workers (reserve workers) = weaken (bounded-workers workers)

------------------------------------------------------------------------

data All {A : Set} (P : A → Set) : List A → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

-- A passing aggregate means every check passed: there is no way to pass by
-- skipping one.
aggregate-sound : ∀ rs → aggregate rs ≡ passed → All (λ r → r ≡ passed) rs
aggregate-sound [] p = []
aggregate-sound (passed ∷ rs) p = refl ∷ aggregate-sound rs p

aggregate-complete : ∀ rs → All (λ r → r ≡ passed) rs → aggregate rs ≡ passed
aggregate-complete [] [] = refl
aggregate-complete (.passed ∷ rs) (refl ∷ ps) = aggregate-complete rs ps

------------------------------------------------------------------------
-- Every implementation has a specification

infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
x ∈ᵇ [] = false
x ∈ᵇ (y ∷ ys) with x == y
... | true = true
... | false = x ∈ᵇ ys

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

-- The rule: each implementation is among the specifications found.
covered : (implementations specifications : List ℕ) → Bool
covered [] specifications = true
covered (i ∷ is) specifications = (i ∈ᵇ specifications) ∧ covered is specifications

∧-true : ∀ a b → (a ∧ b) ≡ true → a ≡ true
∧-true true b p = refl

∧-trueʳ : ∀ a b → (a ∧ b) ≡ true → b ≡ true
∧-trueʳ true b p = p

-- When the rule holds, no implementation is left without one.
covered-sound : ∀ is specifications → covered is specifications ≡ true →
  All (λ i → (i ∈ᵇ specifications) ≡ true) is
covered-sound [] specifications p = []
covered-sound (i ∷ is) specifications p =
  ∧-true (i ∈ᵇ specifications) (covered is specifications) p
  ∷ covered-sound is specifications
      (∧-trueʳ (i ∈ᵇ specifications) (covered is specifications) p)

------------------------------------------------------------------------
open import dependency_policy public using
  (Layer; generic; processor; development; _⊑_; ⊑-refl; ⊑-trans;
   generic-closed; shipped-closed)

-- Machine-readable output is independent of diagnostic progress.
record Streams (A : Set) : Set where
  constructor captured
  field
    output errors : List A

machine : ∀ {A : Set} → Streams A → List A
machine (captured output errors) = output

errors-separate : ∀ {A : Set} (output left right : List A) →
  machine (captured output left) ≡ machine (captured output right)
errors-separate output left right = refl

-- Snapshot paths are classified by their immediate parent directory.
data BaselineParent : Set where
  hidden-snap other-parent : BaselineParent

baseline-location : BaselineParent → Bool
baseline-location hidden-snap = true
baseline-location other-parent = false

baseline-parent : ∀ parent → baseline-location parent ≡ true → parent ≡ hidden-snap
baseline-parent hidden-snap proof = refl

-- Running processes, traversing the file system, hashing, and that the
-- native checker computes these rules are trusted, and covered by the
-- executable cases.
