{-# OPTIONS --safe --without-K #-}

module library_owner where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A model of how the library file that owns a module is found. The search
-- visits the module's directory and then its ancestors. Each directory is
-- modelled by the number of library files it holds.

data Outcome : Set where
  none : Outcome
  owner : ℕ → Outcome    -- found, this many directories above the start
  several : ℕ → Outcome  -- a directory with two or more library files

search : ℕ → List ℕ → Outcome
search above [] = none
search above (zero ∷ rest) = search (suc above) rest
search above (suc zero ∷ rest) = owner above
search above (suc (suc _) ∷ rest) = several above

locate : List ℕ → Outcome
locate = search zero

-- Directories without library files are skipped: empty directories below
-- the first directory with a library file only move the owner up.

data All-empty : List ℕ → Set where
  done : All-empty []
  skip : ∀ {rest} → All-empty rest → All-empty (zero ∷ rest)

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List ℕ → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

_+_ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

skip-empty : ∀ above empty rest → All-empty empty →
  search above (empty ++ rest) ≡ search (length empty + above) rest
skip-empty above [] rest done = refl
skip-empty above (zero ∷ empty) rest (skip proof)
  rewrite skip-empty (suc above) empty rest proof
        | +-suc (length empty) above = refl

-- The nearest library file wins: whatever lies further up is not visited.

nearest : ∀ empty rest → All-empty empty →
  locate (empty ++ (suc zero ∷ rest)) ≡ owner (length empty + zero)
nearest empty rest proof = skip-empty zero empty (suc zero ∷ rest) proof

-- Two library files in one directory are an error, even when an ancestor
-- has exactly one.

ambiguous : ∀ n rest → locate (suc (suc n) ∷ rest) ≡ several zero
ambiguous n rest = refl

------------------------------------------------------------------------
-- The owner, stated without the search

-- A specification that does not mention the order of the walk: the library
-- file `n` directories up owns the module when no directory below it holds
-- a library file and that directory holds exactly one.

data Owns : List ℕ → ℕ → Set where
  here : ∀ {rest} → Owns (suc zero ∷ rest) zero
  up : ∀ {rest n} → Owns rest n → Owns (zero ∷ rest) (suc n)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

+-zero : ∀ n → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

-- The walk finds every owner, counted from where it starts.

search-complete : ∀ above {ds n} → Owns ds n → search above ds ≡ owner (n + above)
search-complete above here = refl
search-complete above (up {n = n} owns)
  rewrite search-complete (suc above) owns | +-suc n above = refl

-- Whatever the walk reports as the owner is one.

data Found (ds : List ℕ) (above found : ℕ) : Set where
  found-at : ∀ n → found ≡ n + above → Owns ds n → Found ds above found

search-sound : ∀ above ds {found} → search above ds ≡ owner found →
  Found ds above found
search-sound above [] ()
search-sound above (zero ∷ rest) eq with search-sound (suc above) rest eq
... | found-at n refl owns = found-at (suc n) (+-suc n above) (up owns)
search-sound above (suc zero ∷ rest) refl = found-at zero refl here
search-sound above (suc (suc _) ∷ rest) ()

locate-sound : ∀ ds {n} → locate ds ≡ owner n → Owns ds n
locate-sound ds eq with search-sound zero ds eq
... | found-at n refl owns rewrite +-zero n = owns

locate-complete : ∀ {ds n} → Owns ds n → locate ds ≡ owner n
locate-complete {n = n} owns = shift (search-complete zero owns) (+-zero n)
  where
  shift : ∀ {o x y} → o ≡ owner x → x ≡ y → o ≡ owner y
  shift eq refl = eq

-- A module has at most one owning library file.

owner-unique : ∀ {ds m n} → Owns ds m → Owns ds n → m ≡ n
owner-unique here here = refl
owner-unique (up p) (up q) rewrite owner-unique p q = refl

-- When the walk reports an ambiguous directory or finds nothing, no library
-- file owns the module: agx's errors and its library-less check are not a
-- choice among owners.

ambiguous-has-no-owner : ∀ {ds k n} → locate ds ≡ several k → ¬ Owns ds n
ambiguous-has-no-owner {n = n} eq owns with search-complete zero owns
... | found rewrite eq with found
... | ()

none-has-no-owner : ∀ {ds n} → locate ds ≡ none → ¬ Owns ds n
none-has-no-owner {n = n} eq owns with search-complete zero owns
... | found rewrite eq with found
... | ()
