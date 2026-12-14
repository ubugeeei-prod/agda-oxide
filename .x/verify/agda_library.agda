{-# OPTIONS --safe --without-K #-}

module agda_library where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Unit using (⊤; tt)

-- Library names are numbers here. `deps` answers the dependencies of a
-- known library. The visited list is kept newest first, the reverse of the
-- implementation's order, which does not change which names it holds.

Deps : Set
Deps = ℕ → Maybe (List ℕ)

_∈ᵇ_ : ℕ → List ℕ → Bool
n ∈ᵇ [] = false
n ∈ᵇ (m ∷ ms) = found (n == m)
  where
  found : Bool → Bool
  found true = true
  found false = n ∈ᵇ ms

data Outcome : Set where
  cycle unknown : Outcome
  visited : List ℕ → Outcome

-- Appending a name that is already present keeps the list unchanged.
add : ℕ → List ℕ → Bool → Outcome
add n vs true = visited vs
add n vs false = visited (n ∷ vs)

finish : ℕ → Outcome → Outcome
finish n (visited vs) = add n vs (n ∈ᵇ vs)
finish n other = other

-- The fuel stands for the implementation's bound on the visiting path: one
-- more than the number of libraries.
mutual
  visit : ℕ → Deps → List ℕ → List ℕ → ℕ → Outcome
  visit zero deps path vs n = cycle
  visit (suc f) deps path vs n =
    step f deps path vs n (n ∈ᵇ path) (n ∈ᵇ vs) (deps n)

  step : ℕ → Deps → List ℕ → List ℕ → ℕ → Bool → Bool → Maybe (List ℕ) →
    Outcome
  step f deps path vs n true _ _ = cycle
  step f deps path vs n false true _ = visited vs
  step f deps path vs n false false nothing = unknown
  step f deps path vs n false false (just ds) =
    finish n (visit-all f deps (n ∷ path) vs ds)

  visit-all : ℕ → Deps → List ℕ → List ℕ → List ℕ → Outcome
  visit-all f deps path vs [] = visited vs
  visit-all f deps path vs (d ∷ ds) =
    continue f deps path ds (visit f deps path vs d)

  continue : ℕ → Deps → List ℕ → List ℕ → Outcome → Outcome
  continue f deps path ds (visited vs) = visit-all f deps path vs ds
  continue f deps path ds other = other

------------------------------------------------------------------------
-- Each library appears at most once in a closure

data Distinct : List ℕ → Set where
  [] : Distinct []
  _∷_ : ∀ {n ns} → (n ∈ᵇ ns) ≡ false → Distinct ns → Distinct (n ∷ ns)

Fine : Outcome → Set
Fine (visited vs) = Distinct vs
Fine cycle = ⊤
Fine unknown = ⊤

add-fine : ∀ n vs b → (n ∈ᵇ vs) ≡ b → Distinct vs → Fine (add n vs b)
add-fine n vs true _ d = d
add-fine n vs false p d = p ∷ d

finish-fine : ∀ n o → Fine o → Fine (finish n o)
finish-fine n (visited vs) d = add-fine n vs (n ∈ᵇ vs) refl d
finish-fine n cycle _ = tt
finish-fine n unknown _ = tt

mutual
  visit-fine : ∀ f deps path vs n → Distinct vs →
    Fine (visit f deps path vs n)
  visit-fine zero deps path vs n d = tt
  visit-fine (suc f) deps path vs n d =
    step-fine f deps path vs n (n ∈ᵇ path) (n ∈ᵇ vs) (deps n) d

  step-fine : ∀ f deps path vs n b c m → Distinct vs →
    Fine (step f deps path vs n b c m)
  step-fine f deps path vs n true c m d = tt
  step-fine f deps path vs n false true m d = d
  step-fine f deps path vs n false false nothing d = tt
  step-fine f deps path vs n false false (just ds) d =
    finish-fine n (visit-all f deps (n ∷ path) vs ds)
      (visit-all-fine f deps (n ∷ path) vs ds d)

  visit-all-fine : ∀ f deps path vs ds → Distinct vs →
    Fine (visit-all f deps path vs ds)
  visit-all-fine f deps path vs [] d = d
  visit-all-fine f deps path vs (x ∷ ds) d =
    continue-fine f deps path ds (visit f deps path vs x)
      (visit-fine f deps path vs x d)

  continue-fine : ∀ f deps path ds o → Fine o →
    Fine (continue f deps path ds o)
  continue-fine f deps path ds (visited vs) d = visit-all-fine f deps path vs ds d
  continue-fine f deps path ds cycle _ = tt
  continue-fine f deps path ds unknown _ = tt

------------------------------------------------------------------------
-- Examples: a shared dependency is visited once, and a cycle fails

diamond : Deps
diamond zero = just (suc zero ∷ suc (suc zero) ∷ [])
diamond (suc zero) = just (suc (suc zero) ∷ [])
diamond (suc (suc zero)) = just []
diamond _ = nothing

shared-once : visit 4 diamond [] [] 0 ≡ visited (0 ∷ 1 ∷ 2 ∷ [])
shared-once = refl

loop : Deps
loop zero = just (suc zero ∷ [])
loop (suc zero) = just (zero ∷ [])
loop _ = nothing

cycle-fails : visit 3 loop [] [] 0 ≡ cycle
cycle-fails = refl

missing-fails : visit 3 loop [] [] 5 ≡ unknown
missing-fails = refl

------------------------------------------------------------------------
-- Foreign libraries stay out of safe closures

-- After resolution, a safe library whose resolved dependencies contain a
-- foreign one is rejected. The check below scans the dependencies once;
-- when it succeeds, every dependency of a safe library is safe.

first-foreign : List Bool → Bool
first-foreign [] = false
first-foreign (foreign ∷ rest) with foreign
... | true = true
... | false = first-foreign rest

admitted : Bool → List Bool → Bool
admitted true _ = true
admitted false dependencies with first-foreign dependencies
... | true = false
... | false = true

data AllSafe : List Bool → Set where
  [] : AllSafe []
  _∷_ : ∀ {rest} → ⊤ → AllSafe rest → AllSafe (false ∷ rest)

admitted-safe : ∀ dependencies → admitted false dependencies ≡ true → AllSafe dependencies
admitted-safe [] refl = []
admitted-safe (true ∷ rest) ()
admitted-safe (false ∷ rest) ok = tt ∷ admitted-safe rest ok

foreign-may-depend : ∀ dependencies → admitted true dependencies ≡ true
foreign-may-depend dependencies = refl
