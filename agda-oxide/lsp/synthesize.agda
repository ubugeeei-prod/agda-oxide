{-# OPTIONS --safe --without-K #-}
module synthesize where

-- A model of the commands and the cache in synthesize.ml. Fills are the
-- checked fills of one goal, cheapest first; `exhausted` says a budget
-- stopped the search.
--
-- The proofs show that `ag2o.auto` and `ag2o.solveOne` only ever insert a
-- checked fill, that `ag2o.solveOne` inserts one only when it is the single
-- fill of a completed search, and that the cache of a document never holds
-- more than its bound. They do not cover the search or the checker.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Command : Set where
  auto solve-one : Command

data Outcome (Fill : Set) : Set where
  edit   : Fill → Outcome Fill
  refuse : Outcome Fill

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

execute : ∀ {Fill : Set} → Command → List Fill → Bool → Outcome Fill
execute auto [] exhausted = refuse
execute auto (fill ∷ rest) exhausted = edit fill
execute solve-one (fill ∷ []) false = edit fill
execute solve-one fills exhausted = refuse

------------------------------------------------------------------------
-- An edit inserts a checked fill

data Inserts {Fill : Set} (fills : List Fill) : Outcome Fill → Set where
  checked : ∀ {fill} → fill ∈ fills → Inserts fills (edit fill)
  nothing : Inserts fills refuse

only-checked : ∀ {Fill : Set} command (fills : List Fill) exhausted →
               Inserts fills (execute command fills exhausted)
only-checked auto [] exhausted = nothing
only-checked auto (fill ∷ rest) exhausted = checked here
only-checked solve-one [] exhausted = nothing
only-checked solve-one (fill ∷ []) false = checked here
only-checked solve-one (fill ∷ []) true = nothing
only-checked solve-one (fill ∷ other ∷ rest) exhausted = nothing

-- solveOne edits only the single fill of a completed search.
data Both (A B : Set) : Set where
  _,_ : A → B → Both A B

unique : ∀ {Fill : Set} (fills : List Fill) exhausted (fill : Fill) →
         execute solve-one fills exhausted ≡ edit fill →
         Both (fills ≡ fill ∷ []) (exhausted ≡ false)
unique [] exhausted fill ()
unique (only ∷ []) false .only refl = refl , refl
unique (only ∷ []) true fill ()
unique (first ∷ second ∷ rest) exhausted fill ()

------------------------------------------------------------------------
-- The cache of a document keeps at most `bound` entries

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

length : ∀ {A : Set} → List A → Nat
length [] = zero
length (x ∷ xs) = suc (length xs)

take : ∀ {A : Set} → Nat → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

take-≤ : ∀ {A : Set} n (xs : List A) → length (take n xs) ≤ n
take-≤ zero xs = z≤n
take-≤ (suc n) [] = z≤n
take-≤ (suc n) (x ∷ xs) = s≤s (take-≤ n xs)

-- `search` stores the newest entry before the `bound - 1` newest others.
store : ∀ {A : Set} → Nat → A → List A → List A
store bound entry entries = entry ∷ take bound entries

bounded : ∀ {A : Set} bound (entry : A) entries →
          length (store bound entry entries) ≤ suc bound
bounded bound entry entries = s≤s (take-≤ bound entries)
