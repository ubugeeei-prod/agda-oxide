{-# OPTIONS --safe --without-K #-}

module reflected_terms where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- A tactic's solution is checked like any term

-- `unquote tactic` against a type A runs the tactic on a new hole of type
-- A. The tactic can fill the hole only through `unify`, and tc_interpreter.ml
-- unquotes each side of `unify` with the elaborator, against a common type
-- that the hole's side fixes to A: there is no path from reflected syntax to
-- a solution that skips the checker. The elaborator may defer part of a
-- check as obligations, which the declaration must discharge before it is
-- accepted; `catchTC` drops the obligations of a failed computation along
-- with its solutions.
--
-- The model takes the elaborator as given: `check s A` elaborates reflected
-- syntax s against A to a term and its deferred obligations, and is assumed
-- sound. It proves that a solution the tactic leaves in the hole is then
-- well typed once the obligations hold. The hole cannot occur inside the
-- syntax of the other side, and unifying two other terms is opaque. Tactic
-- arguments (`@(tactic t)`) perform the same `unquote` against the argument's
-- type, so the result covers them as far as they do.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)

record _×_ (A B : Set) : Set where
  constructor _,,_
  field
    first : A
    second : B

module Tactics
  (Term Type Syntax Obligation : Set)
  (Typed : Term → Type → Set)
  (holds : Obligation → Set)
  (check : Syntax → Type → Maybe (Term × List Obligation))
  (equal : Term → Term → Bool)
  (compare : Syntax → Syntax → Maybe (List Obligation))
  where

  data All : List Obligation → Set where
    [] : All []
    _∷_ : ∀ {o os} → holds o → All os → All (o ∷ os)

  _++_ : List Obligation → List Obligation → List Obligation
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  dropped : ∀ xs {ys} → All (xs ++ ys) → All ys
  dropped [] all = all
  dropped (x ∷ xs) (_ ∷ all) = dropped xs all

  kept : ∀ xs {ys} → All (xs ++ ys) → All xs
  kept [] all = []
  kept (x ∷ xs) (h ∷ all) = h ∷ kept xs all

  -- A side of `unify`: the hole, or reflected syntax.
  data Side : Set where
    hole : Side
    quoted : Syntax → Side

  data Tactic (A : Set) : Set₁ where
    return : A → Tactic A
    bind : {B : Set} → Tactic B → (B → Tactic A) → Tactic A
    failure : Tactic A
    catch : Tactic A → Tactic A → Tactic A
    unify : Side → Side → (⊤ → Tactic A) → Tactic A

  data Hole : Set where
    empty : Hole
    filled : Term → Hole

  record State : Set where
    constructor state
    field
      contents : Hole
      obligations : List Obligation

  data Result (A : Set) : Set where
    done : A → State → Result A
    failed : Result A
    exhausted : Result A

  -- Fill or compare the hole with the elaboration of `s` against the hole's
  -- type.
  fill : Type → Syntax → State → Maybe State
  fill type s (state contents obligations) with check s type
  ... | nothing = nothing
  ... | just (t ,, new) with contents
  ...   | empty = just (state (filled t) (new ++ obligations))
  ...   | filled u with equal u t
  ...     | true = just (state (filled u) (new ++ obligations))
  ...     | false = nothing

  step : Type → Side → Side → State → Maybe State
  step type hole hole now = just now
  step type hole (quoted s) now = fill type s now
  step type (quoted s) hole now = fill type s now
  step type (quoted s) (quoted s′) (state contents obligations)
    with compare s s′
  ... | nothing = nothing
  ... | just new = just (state contents (new ++ obligations))

  perform : {A : Set} → ℕ → Type → Tactic A → State → Result A
  perform zero type _ _ = exhausted
  perform (suc fuel) type (return x) now = done x now
  perform (suc fuel) type (bind m f) now with perform fuel type m now
  ... | done x later = perform fuel type (f x) later
  ... | failed = failed
  ... | exhausted = exhausted
  perform (suc fuel) type failure now = failed
  perform (suc fuel) type (catch m h) now with perform fuel type m now
  ... | done x later = done x later
  ... | failed = perform fuel type h now
  ... | exhausted = exhausted
  perform (suc fuel) type (unify left right k) now with step type left right now
  ... | nothing = failed
  ... | just later = perform fuel type (k tt) later

  -- The elaborator's soundness, assumed: what it builds has the type it
  -- was checked against once its obligations hold.
  module Sound
    (check-sound : ∀ {s type t new} → check s type ≡ just (t ,, new) →
      All new → Typed t type)
    where

    -- A state is sound for a type when a term in the hole has that type
    -- whenever the state's obligations hold.
    Sound : Type → State → Set
    Sound type (state empty obligations) = ⊤
    Sound type (state (filled t) obligations) = All obligations → Typed t type

    weaken : ∀ type {contents} new obligations →
      Sound type (state contents obligations) →
      Sound type (state contents (new ++ obligations))
    weaken type {empty} new obligations sound = tt
    weaken type {filled t} new obligations sound all =
      sound (dropped new all)

    fill-sound : ∀ type s now {later} → fill type s now ≡ just later →
      Sound type now → Sound type later
    fill-sound type s (state contents obligations) eq sound
      with check s type in checked
    fill-sound type s (state contents obligations) () sound | nothing
    ... | just (t ,, new) with contents
    ...   | empty with eq
    ...     | refl = λ all → check-sound checked (kept new all)
    fill-sound type s (state contents obligations) eq sound
      | just (t ,, new) | filled u with equal u t
    ...   | true with eq
    ...     | refl = weaken type {filled u} new obligations sound
    fill-sound type s (state contents obligations) () sound
      | just (t ,, new) | filled u | false

    step-sound : ∀ type left right now {later} →
      step type left right now ≡ just later →
      Sound type now → Sound type later
    step-sound type hole hole now refl sound = sound
    step-sound type hole (quoted s) now eq sound = fill-sound type s now eq sound
    step-sound type (quoted s) hole now eq sound = fill-sound type s now eq sound
    step-sound type (quoted s) (quoted s′) (state contents obligations) eq sound
      with compare s s′
    step-sound type (quoted s) (quoted s′) (state contents obligations) () sound
      | nothing
    ... | just new with eq
    ...   | refl = weaken type {contents} new obligations sound

    -- Every operation keeps the state sound, and a failed computation under
    -- catchTC hands its handler the state from before it.
    perform-sound : ∀ {A} fuel type (m : Tactic A) now {x later} →
      perform fuel type m now ≡ done x later →
      Sound type now → Sound type later
    perform-sound zero type m now () sound
    perform-sound (suc fuel) type (return x) now refl sound = sound
    perform-sound (suc fuel) type (bind m f) now eq sound
      with perform fuel type m now in first
    ... | done y middle =
      perform-sound fuel type (f y) middle eq
        (perform-sound fuel type m now first sound)
    perform-sound (suc fuel) type (bind m f) now () sound | failed
    perform-sound (suc fuel) type (bind m f) now () sound | exhausted
    perform-sound (suc fuel) type failure now () sound
    perform-sound (suc fuel) type (catch m h) now eq sound
      with perform fuel type m now in first
    ... | done y middle with eq
    ...   | refl = perform-sound fuel type m now first sound
    perform-sound (suc fuel) type (catch m h) now eq sound | failed =
      perform-sound fuel type h now eq sound
    perform-sound (suc fuel) type (catch m h) now () sound | exhausted
    perform-sound (suc fuel) type (unify left right k) now eq sound
      with step type left right now in stepped
    perform-sound (suc fuel) type (unify left right k) now () sound | nothing
    ... | just middle =
      perform-sound fuel type (k tt) middle eq
        (step-sound type left right now stepped sound)

    -- `unquote tactic` against a type starts from an empty hole. Whatever
    -- the tactic leaves there has that type once the obligations it leaves
    -- behind hold. An empty hole is no solution: the metavariable stays
    -- unsolved and the declaration is not accepted.
    unquote-sound : ∀ {A} fuel type (m : Tactic A) {x t obligations} →
      perform fuel type m (state empty []) ≡ done x (state (filled t) obligations) →
      All obligations → Typed t type
    unquote-sound fuel type m eq =
      perform-sound fuel type m (state empty []) eq tt
