{-# OPTIONS --safe --without-K #-}

module reflection_declarations where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

------------------------------------------------------------------------
-- Track one fresh auxiliary by global identity. The run that reserved
-- it must also declare and define it. An unused freshName is permitted.
-- The obligation to supply a body starts when declareDef succeeds.
module MacroGeneration where
  open import Agda.Builtin.Nat using (_==_)

  data Action : Set where
    reserve declare define : Action

  data Event : Set where
    by : (run-id : ℕ) → Action → Event

  data Phase : Set where
    absent reserved pending defined : Phase

  advance : Phase → Action → Maybe Phase
  advance absent reserve = just reserved
  advance reserved declare = just pending
  advance pending define = just defined
  advance _ _ = nothing

  finish : Phase → Bool
  finish pending = false
  finish _ = true

  check : ℕ → Maybe Phase → List Event → Bool
  check owner nothing _ = false
  check owner (just s) [] = finish s
  check owner (just s) (by actor op ∷ rest) with actor == owner
  ... | false = false
  ... | true = check owner (advance s op) rest

  same : ∀ n → (n == n) ≡ true
  same zero = refl
  same (suc n) = same n

  identify : ∀ m n → (m == n) ≡ true → m ≡ n
  identify zero zero ok = refl
  identify (suc m) (suc n) ok rewrite identify m n ok = refl

  -- Describe every successful suffix, including those that stop
  -- immediately. Pending functions have no stopping rule.
  data Valid (r : ℕ) : Maybe Phase → List Event → Set where
    idle : Valid r (just absent) []
    unused : Valid r (just reserved) []
    done : Valid r (just defined) []
    fresh : ∀ {xs} → Valid r (just reserved) xs →
      Valid r (just absent) (by r reserve ∷ xs)
    signature : ∀ {xs} → Valid r (just pending) xs →
      Valid r (just reserved) (by r declare ∷ xs)
    body : ∀ {xs} → Valid r (just defined) xs →
      Valid r (just pending) (by r define ∷ xs)

  step : ∀ r s op {xs} → Valid r (advance s op) xs →
    Valid r (just s) (by r op ∷ xs)
  step r absent reserve ok = fresh ok
  step r reserved declare ok = signature ok
  step r pending define ok = body ok

  sound : ∀ r s xs → check r s xs ≡ true → Valid r s xs
  sound r nothing xs ()
  sound r (just absent) [] ok = idle
  sound r (just reserved) [] ok = unused
  sound r (just pending) [] ()
  sound r (just defined) [] ok = done
  sound r (just s) (by actor op ∷ xs) ok with actor == r in eq
  sound r (just s) (by actor op ∷ xs) () | false
  ... | true with identify actor r eq
  ...   | refl = step r s op (sound r (advance s op) xs ok)

  complete : ∀ {r s xs} → Valid r s xs → check r s xs ≡ true
  complete idle = refl
  complete unused = refl
  complete done = refl
  complete {r} (fresh rest) rewrite same r = complete rest
  complete {r} (signature rest) rewrite same r = complete rest
  complete {r} (body rest) rewrite same r = complete rest

  -- Several auxiliaries may be under construction at once. Project the
  -- operation log to the identity being audited, preserving order.
  data Update : Set where
    on-name : ℕ → Event → Update

  history : ℕ → List Update → List Event
  history name [] = []
  history name (on-name id e ∷ us) with id == name
  ... | true = e ∷ history name us
  ... | false = history name us

  audit : ℕ → ℕ → List Update → Bool
  audit r name us = check r (just absent) (history name us)

  data OutcomeFor (r : ℕ) : List Event → Set where
    untouched : OutcomeFor r []
    spare : OutcomeFor r (by r reserve ∷ [])
    generated : OutcomeFor r (by r reserve ∷ by r declare ∷ by r define ∷ [])

  -- Every declared auxiliary in a successful audit has exactly one
  -- reservation and exactly one definition, all in the same run.
  outcomes : ∀ {r xs} → Valid r (just absent) xs → OutcomeFor r xs
  outcomes idle = untouched
  outcomes (fresh unused) = spare
  outcomes (fresh (signature (body done))) = generated

  classify : ∀ r name us → audit r name us ≡ true → OutcomeFor r (history name us)
  classify r name us ok = outcomes (sound r (just absent) (history name us) ok)

  -- Inserting an operation on a different global anywhere in the log
  -- cannot satisfy or invalidate this name's obligation.
  _++_ : List Update → List Update → List Update
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  independent : ∀ name id e before after → (id == name) ≡ false →
    history name (before ++ (on-name id e ∷ after)) ≡ history name (before ++ after)
  independent name id e [] after other rewrite other = refl
  independent name id e (on-name x op ∷ us) after other with x == name
  ... | false = independent name id e us after other
  ... | true rewrite independent name id e us after other = refl

  missing : ∀ r → check r (just absent) (by r reserve ∷ by r declare ∷ []) ≡ false
  missing r rewrite same r | same r = refl

  duplicate-declaration : ∀ r rest →
    check r (just pending) (by r declare ∷ rest) ≡ false
  duplicate-declaration r rest rewrite same r = refl

  duplicate-definition : ∀ r rest →
    check r (just defined) (by r define ∷ rest) ≡ false
  duplicate-definition r rest rewrite same r = refl

  wrong-run : ∀ r actor s op rest → (actor == r) ≡ false →
    check r (just s) (by actor op ∷ rest) ≡ false
  wrong-run r actor s op rest foreign-run rewrite foreign-run = refl

  missing-declaration : ∀ r rest →
    check r (just reserved) (by r define ∷ rest) ≡ false
  missing-declaration r rest rewrite same r = refl

  -- The three generation operations of makeAuxiliaryDef.
  auxiliary : ∀ r → check r (just absent)
    (by r reserve ∷ by r declare ∷ by r define ∷ []) ≡ true
  auxiliary r = complete {r} (fresh (signature (body done)))

  -- Defining helper 8 leaves helper 7 pending, even in the same run.
  two-helpers : List Update
  two-helpers =
    on-name 7 (by 1 reserve) ∷ on-name 8 (by 1 reserve) ∷
    on-name 8 (by 1 declare) ∷ on-name 7 (by 1 declare) ∷
    on-name 8 (by 1 define) ∷ []

  first-pending : audit 1 7 two-helpers ≡ false
  first-pending = refl

  second-defined : audit 1 8 two-helpers ≡ true
  second-defined = refl
