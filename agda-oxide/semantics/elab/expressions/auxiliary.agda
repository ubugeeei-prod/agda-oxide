{-# OPTIONS --safe --without-K #-}

module auxiliary where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

record Permit (n : ℕ) : Set where
  constructor permit

select : (n : ℕ) .{{_ : Permit n}} → Bool
select n = true

use-permit : (n : ℕ) .{{_ : Permit n}} → ℕ
use-permit n = n

local-instance : (n : ℕ) .{{_ : Permit n}} → ℕ
local-instance n = local
  where
  local : ℕ
  local = use-permit n

local-instance-value : local-instance 7 {{permit}} ≡ 7
local-instance-value = refl

with-instance : (n : ℕ) .{{_ : Permit n}} → ℕ
with-instance n with select n
... | true = use-permit n
... | false = zero

with-instance-value : with-instance 5 {{permit}} ≡ 5
with-instance-value = refl

-- A clause that ends in with owns the clauses that follow it while they
-- carry enough with-patterns; the first clause that does not ends the group.
-- Clauses are represented by whether they qualify.

infixr 5 _++_

_++_ : List Bool → List Bool → List Bool
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The clauses owned by the parent.
owned : List Bool → List Bool
owned [] = []
owned (true ∷ cs) = true ∷ owned cs
owned (false ∷ cs) = []

-- The clauses left for the enclosing level.
rest : List Bool → List Bool
rest [] = []
rest (true ∷ cs) = rest cs
rest (false ∷ cs) = false ∷ cs

-- Grouping loses no clause and reorders none.
split-lossless : ∀ cs → owned cs ++ rest cs ≡ cs
split-lossless [] = refl
split-lossless (true ∷ cs) rewrite split-lossless cs = refl
split-lossless (false ∷ cs) = refl

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

all : List Bool → Bool
all [] = true
all (c ∷ cs) = c ∧ all cs

-- Every owned clause qualifies.
owned-qualify : ∀ cs → all (owned cs) ≡ true
owned-qualify [] = refl
owned-qualify (true ∷ cs) = owned-qualify cs
owned-qualify (false ∷ cs) = refl

data Stops : List Bool → Set where
  empty : Stops []
  at-other : ∀ cs → Stops (false ∷ cs)

-- The group ends at the end of the definition or at a clause that does not
-- qualify: the parent never skips over a clause of another group.
rest-stops : ∀ cs → Stops (rest cs)
rest-stops [] = empty
rest-stops (true ∷ cs) = rest-stops cs
rest-stops (false ∷ cs) = at-other cs

-- Simultaneous inline patterns share one coverage problem. The equality
-- rules out the omitted false branch, and the auxiliary computes as a
-- conventional with clause would.
inline-true : (flag : Bool) → flag ≡ true → ℕ
inline-true flag proof with true ← flag | refl ← proof = 1

clause-true : (flag : Bool) → flag ≡ true → ℕ
clause-true flag proof with flag | proof
... | true | refl = 1

inline-agrees : ∀ flag proof → inline-true flag proof ≡ clause-true flag proof
inline-agrees true refl = refl

data Box : Set where
  box : ℕ → Box

inline-unbox : Box → ℕ
inline-unbox value with box n <- value = n

inline-unbox-β : ∀ n → inline-unbox (box n) ≡ n
inline-unbox-β n = refl

inline-shadow : ℕ → ℕ
inline-shadow n with n ← suc n = n

inline-with-local : ℕ → ℕ
inline-with-local n with next ← suc n
  = local
  where
  local : ℕ
  local = next

inline-with-local-value : inline-with-local 3 ≡ 4
inline-with-local-value = refl

-- A consecutive group can use names bound by the preceding group.
inline-chain : ℕ → ℕ
inline-chain n with first ← suc n
               with second ← suc first
               = second

inline-chain-β : inline-chain 1 ≡ 3
inline-chain-β = refl

inline-shadow-β : ∀ n → inline-shadow n ≡ suc n
inline-shadow-β n = refl

-- A group may be empty: then the with has no clauses and coverage fails.
_ : owned (false ∷ true ∷ []) ≡ []
_ = refl

_ : owned (true ∷ true ∷ false ∷ true ∷ []) ≡ true ∷ true ∷ []
_ = refl

-- Ellipsis expansion and the alignment of with-patterns with the abstracted
-- values are covered by the executable cases.

-- The nested ellipsis selects the newest inherited n, while the equation
-- binder yields to the pattern in its own scope.
shadowed : ℕ → ℕ
shadowed n with suc n in n
... | n with suc n
...   | w = n + w

shadowed-value : shadowed 3 ≡ 9
shadowed-value = refl

-- The inline name survives the written with patterns and another abstraction.
mixed : ℕ → Bool → ℕ
mixed n b with box k ← box (suc n) | b
... | true with n
...   | zero = k
...   | suc _ = k
mixed n b | false = k

mixed-true : mixed 3 true ≡ 4
mixed-true = refl

mixed-false : mixed 3 false ≡ 4
mixed-false = refl

module ClauseContext where
  right-zero : (k : ℕ) → k + 0 ≡ k
  right-zero zero = refl
  right-zero (suc k) rewrite right-zero k = refl

  data Holds : ℕ → ℕ → Set where
    witness : (x y : ℕ) → Holds x y

  choose : (k o p : ℕ) → Holds (k + o) (k + p)
  choose k (suc o) (suc p) = witness _ _
  choose k o zero with true
  ... | b rewrite right-zero k = witness (k + o) k
  choose k zero (suc p) = witness _ _

  rewritten : (k o p : ℕ) → Holds (k + o) (k + p)
  rewritten k (suc o) (suc p) = witness _ _
  rewritten k o zero rewrite right-zero k = witness (k + o) k
  rewritten k zero (suc p) = witness _ _

  result : choose 2 0 0 ≡ witness 2 2
  result = refl

  data Evidence (n : ℕ) : Set where
    evidence : n + 0 ≡ n → Evidence n

  inline-rewrite : (n : ℕ) → n + 0 ≡ n
  inline-rewrite n with evidence eq ← evidence (right-zero n) rewrite eq = refl

  inline-result : inline-rewrite 3 ≡ refl
  inline-result = refl

-- If each branch ignores the dependent witness, projecting the tag
-- before splitting preserves the answer. The witnesses may even
-- inhabit different families. No proof irrelevance is assumed.
module TagProjection (A : Set) (yes no : A) where
  import Agda.Builtin.Sigma as S

  branch : Bool → A
  branch true = yes
  branch false = no

  original : (W : Bool → Set) → S.Σ Bool W → A
  original W (true S., _) = yes
  original W (false S., _) = no

  project : (W : Bool → Set) (p : S.Σ Bool W) →
            original W p ≡ branch (S.fst p)
  project W (true S., _) = refl
  project W (false S., _) = refl

  independent : (W V : Bool → Set) (b : Bool) (w : W b) (v : V b) →
                original W (b S., w) ≡ original V (b S., v)
  independent W V true w v = refl
  independent W V false w v = refl
