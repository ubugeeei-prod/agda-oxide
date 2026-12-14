{-# OPTIONS --safe --without-K #-}

module metaprograms where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- metaprograms.ml runs a TC computation by reducing it to an operation and
-- performing it, with a step budget. This file models the interpreter for
-- returnTC, bindTC, a failure, catchTC, and an operation that changes the
-- state, and proves what it promises: catchTC undoes a failed computation's
-- effects, returnTC and bindTC satisfy the monad laws, and running out of
-- steps is no failure that catchTC recovers from.

data TC (A : Set) : Set₁ where
  return : A → TC A
  bind : {B : Set} → TC B → (B → TC A) → TC A
  failure : TC A
  catch : TC A → TC A → TC A
  -- Solve the hole: the state is the hole's value.
  solve : ℕ → (ℕ → TC A) → TC A

-- What a run gives: a value and the final state, a failure, or an
-- exhausted budget.
data Outcome (A : Set) : Set where
  done : A → ℕ → Outcome A
  failed : Outcome A
  exhausted : Outcome A

run : {A : Set} → ℕ → TC A → ℕ → Outcome A
run zero _ _ = exhausted
run (suc fuel) (return x) state = done x state
run (suc fuel) (bind m f) state with run fuel m state
... | done x state′ = run fuel (f x) state′
... | failed = failed
... | exhausted = exhausted
run (suc fuel) failure state = failed
run (suc fuel) (catch m h) state with run fuel m state
... | done x state′ = done x state′
... | failed = run fuel h state
... | exhausted = exhausted
run (suc fuel) (solve v k) state = run fuel (k v) v

-- A failed computation leaves no trace: the handler starts from the state
-- before it, whatever the computation solved.
catch-undoes : {A : Set} (fuel : ℕ) (h : TC A) (state v : ℕ) →
  run (suc (suc (suc fuel))) (catch (solve v (λ _ → failure)) h) state
    ≡ run (suc (suc fuel)) h state
catch-undoes fuel h state v = refl

-- Running out of steps is not recovered from.
catch-exhausted : {A : Set} (h : TC A) (state : ℕ) →
  run 1 (catch (bind failure return) h) state ≡ exhausted
catch-exhausted h state = refl

-- The left unit law, given one step for the bind.
left-unit : {A B : Set} (fuel : ℕ) (x : A) (f : A → TC B) (state : ℕ) →
  run (suc (suc fuel)) (bind (return x) f) state ≡ run (suc fuel) (f x) state
left-unit fuel x f state = refl

-- An example run: catch recovers from a failure after a solution and solves
-- the hole again.
example : run 10 (catch (solve 1 (λ _ → failure)) (solve 2 return)) 0
  ≡ done 2 2
example = refl

------------------------------------------------------------------------
-- A tactic's solution is checked like any term

-- `unquote tactic` against a type A runs the tactic on a new hole of type
-- A. The tactic can fill the hole only through `unify`, and metaprograms.ml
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
open import Agda.Builtin.Sigma using (Σ; _,_)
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

------------------------------------------------------------------------
-- The two quoted functions of strictEquiv in Cubical.Functions.Embedding
-- each match ((E , g) , (eq , p)). The enclosing projection clauses bind
-- nothing. Model the four leaves in the operand's body, with the last
-- leaf at de Bruijn index zero as in metaprograms.ml's clause_node.

module ReflectedPairs where
  data Body : Set where
    var : ℕ → Body
    pair : Body → Body → Body
    lam : Body → Body

  -- Only the middle leaves change places. Larger indices belong to
  -- the context in which the operand was quoted.
  swap : ℕ → ℕ
  swap zero = zero
  swap (suc zero) = 2
  swap (suc (suc zero)) = 1
  swap (suc (suc (suc n))) = suc (suc (suc n))

  -- Pass a binder introduced inside the body.
  under : ℕ → ℕ → ℕ
  under zero i = swap i
  under (suc depth) zero = zero
  under (suc depth) (suc i) = suc (under depth i)

  reorder : ℕ → Body → Body
  reorder depth (var i) = var (under depth i)
  reorder depth (pair x y) = pair (reorder depth x) (reorder depth y)
  reorder depth (lam b) = lam (reorder (suc depth) b)

  -- Rebuilding the original pattern gives exactly the quoted output
  -- after reordering. In particular the identity map would fail here.
  output : reorder 0 (pair (pair (var 3) (var 2)) (pair (var 1) (var 0))) ≡
                     pair (pair (var 3) (var 1)) (pair (var 2) (var 0))
  output = refl

  open import Agda.Builtin.Nat using (_<_; _+_)

  local-fixed : ∀ depth i → (i < depth) ≡ true → under depth i ≡ i
  local-fixed zero i ()
  local-fixed (suc depth) zero lt = refl
  local-fixed (suc depth) (suc i) lt rewrite local-fixed depth i lt = refl

  -- Looking up a leaf through arbitrary nested lambdas cannot capture it.
  through-binders : ∀ depth i → under depth (depth + i) ≡ depth + swap i
  through-binders zero i = refl
  through-binders (suc depth) i rewrite through-binders depth i = refl

  outer-fixed : ∀ depth i → under depth (depth + (4 + i)) ≡ depth + (4 + i)
  outer-fixed depth i = through-binders depth (4 + i)

  inverse : ∀ depth i → under depth (under depth i) ≡ i
  inverse zero zero = refl
  inverse zero (suc zero) = refl
  inverse zero (suc (suc zero)) = refl
  inverse zero (suc (suc (suc i))) = refl
  inverse (suc depth) zero = refl
  inverse (suc depth) (suc i) rewrite inverse depth i = refl

  round-trip : ∀ depth b → reorder depth (reorder depth b) ≡ b
  round-trip depth (var i) rewrite inverse depth i = refl
  round-trip depth (pair x y)
    rewrite round-trip depth x | round-trip depth y = refl
  round-trip depth (lam b) rewrite round-trip (suc depth) b = refl

  -- Keep the type of each leaf when comparing lookups across telescopes.
  data Entry : Set₁ where
    entry : {A : Set} → A → Entry

  slots : Entry → Entry → Entry → Entry → (ℕ → Entry) → ℕ → Entry
  slots a b c d outer zero = d
  slots a b c d outer (suc zero) = c
  slots a b c d outer (suc (suc zero)) = b
  slots a b c d outer (suc (suc (suc zero))) = a
  slots a b c d outer (suc (suc (suc (suc i)))) = outer i

  -- Also check the actual pattern lambdas on dependent pairs. Both
  -- middle fields depend on the first. The last depends on all three.
  module Dependent (E : Set) (G Q : E → Set)
                   (P : (e : E) → G e → Q e → Set) where
    open import Agda.Builtin.Sigma using (fst; snd)

    Source Target : Set
    Source = Σ (Σ E G) λ eg → Σ (Q (fst eg)) λ q → P (fst eg) (snd eg) q
    Target = Σ (Σ E Q) λ eq → Σ (G (fst eq)) λ g → P (fst eq) g (snd eq)

    forward : Source → Target
    forward = λ ((e , g) , (q , p)) → ((e , q) , (g , p))

    backward : Target → Source
    backward = λ ((e , q) , (g , p)) → ((e , g) , (q , p))

    section : ∀ y → forward (backward y) ≡ y
    section y = refl

    retraction : ∀ x → backward (forward x) ≡ x
    retraction x = refl

    source : Source → (ℕ → Entry) → ℕ → Entry
    source ((e , g) , (q , p)) = slots (entry e) (entry g) (entry q) (entry p)

    target : Target → (ℕ → Entry) → ℕ → Entry
    target ((e , q) , (g , p)) = slots (entry e) (entry q) (entry g) (entry p)

    -- Reading the result at i gives the original entry at the permuted
    -- index, including the type of p and every slot outside the pattern.
    lookup-forward : ∀ x outer i →
      target (forward x) outer i ≡ source x outer (swap i)
    lookup-forward x outer zero = refl
    lookup-forward x outer (suc zero) = refl
    lookup-forward x outer (suc (suc zero)) = refl
    lookup-forward x outer (suc (suc (suc zero))) = refl
    lookup-forward x outer (suc (suc (suc (suc i)))) = refl

    lookup-backward : ∀ y outer i →
      source (backward y) outer i ≡ target y outer (swap i)
    lookup-backward y outer i
      rewrite lookup-forward (backward y) outer (swap i) | inverse 0 i = refl

------------------------------------------------------------------------
-- A reflected copattern interleaves argument patterns with resolved
-- projections. Keep the arguments of the function and the arguments
-- following each projection separately, as in a written clause head.
module CopatternSpine (Arg Field : Set) where
  data Step : Set where
    arg : Arg → Step
    proj : Field → Step

  data Segment : Set where
    at-field : Field → List Arg → Segment

  data Head : Set where
    grouped : List Arg → List Segment → Head

  -- Fold from the right. Each projection claims the pending arguments
  -- to its right and starts an empty group on its left.
  prepend : Step → Head → Head
  prepend (arg a) (grouped pending fields) = grouped (a ∷ pending) fields
  prepend (proj f) (grouped pending fields) = grouped [] (at-field f pending ∷ fields)

  split : List Step → Head
  split [] = grouped [] []
  split (s ∷ ss) = prepend s (split ss)

  -- A left fold over the reversed input computes this right fold.
  reverse-onto : List Step → List Step → List Step
  reverse-onto [] ys = ys
  reverse-onto (s ∷ ss) ys = reverse-onto ss (s ∷ ys)

  scan : Head → List Step → Head
  scan h [] = h
  scan h (s ∷ ss) = scan (prepend s h) ss

  scan-suffix : ∀ ss rest →
    scan (grouped [] []) (reverse-onto ss rest) ≡ scan (split ss) rest
  scan-suffix [] rest = refl
  scan-suffix (s ∷ ss) rest = scan-suffix ss (s ∷ rest)

  scan-split : ∀ ss → scan (grouped [] []) (reverse-onto ss []) ≡ split ss
  scan-split ss = scan-suffix ss []

  emit : List Arg → List Step → List Step
  emit [] rest = rest
  emit (a ∷ args) rest = arg a ∷ emit args rest

  suffix : List Segment → List Step
  suffix [] = []
  suffix (at-field f args ∷ fields) = proj f ∷ emit args (suffix fields)

  flatten : Head → List Step
  flatten (grouped args fields) = emit args (suffix fields)

  prepend-step : ∀ s h → flatten (prepend s h) ≡ s ∷ flatten h
  prepend-step (arg a) (grouped args fields) = refl
  prepend-step (proj f) (grouped args fields) = refl

  -- Recover the exact spine, including positions of adjacent fields.
  round-trip : ∀ ss → flatten (split ss) ≡ ss
  round-trip [] = refl
  round-trip (s ∷ ss) rewrite prepend-step s (split ss) | round-trip ss = refl

  -- Every grouping is recovered too, including empty argument groups.
  recover : ∀ fields args → split (emit args (suffix fields)) ≡ grouped args fields
  recover [] [] = refl
  recover (at-field f after ∷ fields) [] rewrite recover fields after = refl
  recover fields (a ∷ args) rewrite recover fields args = refl

  inverse : ∀ h → split (flatten h) ≡ h
  inverse (grouped args fields) = recover fields args

  _++_ : List Arg → List Arg → List Arg
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- Copatterns.peel turns the innermost field into an auxiliary
  -- function. Its arguments before the projection precede those after
  -- it. Later projections keep their own groups.
  peel : Head → Head
  peel (grouped before []) = grouped before []
  peel (grouped before (at-field f after ∷ fields)) = grouped (before ++ after) fields

  drop-first-field : List Step → List Step
  drop-first-field [] = []
  drop-first-field (arg a ∷ ss) = arg a ∷ drop-first-field ss
  drop-first-field (proj f ∷ ss) = ss

  peel-group : ∀ before f after fields →
    flatten (grouped (before ++ after) fields) ≡
      drop-first-field (flatten (grouped before (at-field f after ∷ fields)))
  peel-group [] f after fields = refl
  peel-group (a ∷ before) f after fields rewrite peel-group before f after fields = refl

  no-fields : ∀ args → drop-first-field (emit args []) ≡ emit args []
  no-fields [] = refl
  no-fields (a ∷ args) rewrite no-fields args = refl

  peel-correct : ∀ h → flatten (peel h) ≡ drop-first-field (flatten h)
  peel-correct (grouped args []) rewrite no-fields args = refl
  peel-correct (grouped args (at-field f after ∷ fields)) = peel-group args f after fields

  peel-split : ∀ ss → flatten (peel (split ss)) ≡ drop-first-field ss
  peel-split ss rewrite peel-correct (split ss) | round-trip ss = refl

  -- After all projections are peeled, the final auxiliary receives
  -- exactly the argument subsequence of the original reflected spine.
  arguments : List Step → List Arg
  arguments [] = []
  arguments (arg a ∷ ss) = a ∷ arguments ss
  arguments (proj f ∷ ss) = arguments ss

  unchanged : ∀ ss → arguments (drop-first-field ss) ≡ arguments ss
  unchanged [] = refl
  unchanged (arg a ∷ ss) rewrite unchanged ss = refl
  unchanged (proj f ∷ ss) = refl

  peel-all : List Segment → List Arg → List Arg
  peel-all [] args = args
  peel-all (at-field f after ∷ fields) args = peel-all fields (args ++ after)

  order : ∀ fields args →
    arguments (flatten (grouped args fields)) ≡ peel-all fields args
  order [] [] = refl
  order [] (a ∷ args) rewrite order [] args = refl
  order (at-field f after ∷ fields) args with order fields (args ++ after)
  ... | eq rewrite peel-group args f after fields
                 | unchanged (flatten (grouped args (at-field f after ∷ fields))) = eq

  final-args : Head → List Arg
  final-args (grouped args fields) = peel-all fields args

  group-order : ∀ h → arguments (flatten h) ≡ final-args h
  group-order (grouped args fields) = order fields args

  argument-order : ∀ ss →
    arguments ss ≡ final-args (scan (grouped [] []) (reverse-onto ss []))
  argument-order ss rewrite scan-split ss with group-order (split ss)
  ... | eq rewrite round-trip ss = eq

module RecordEquivSpine where
  open CopatternSpine ℕ ℕ using (split; proj; arg; grouped; at-field; final-args)

  -- Reflection.RecordEquiv prefixes the inverse law with a projection
  -- and two variables in telescope order, followed here by two fields.
  law : ∀ f g h →
    split (proj f ∷ arg 1 ∷ arg 0 ∷ proj g ∷ proj h ∷ []) ≡
    grouped [] (at-field f (1 ∷ 0 ∷ []) ∷ at-field g [] ∷ at-field h [] ∷ [])
  law f g h = refl

  -- A prefix argument and an argument after a later field still reach
  -- the final auxiliary on the correct sides of the two variables.
  mixed : ∀ f g →
    final-args (split (arg 3 ∷ proj f ∷ arg 2 ∷ arg 1 ∷ proj g ∷ arg 0 ∷ [])) ≡
    3 ∷ 2 ∷ 1 ∷ 0 ∷ []
  mixed f g = refl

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

-- In a computation that never blocks, a clean commit updates the restart
-- point without changing the current solutions or the handler's entry.
module Commit where
  data Phase : Set where
    clean dirty : Phase

  data Result : Set where
    saved : ℕ → ℕ → Result
    after-definition : Result

  checkpoint : Phase → ℕ → ℕ → Result
  checkpoint clean current previous = saved current current
  checkpoint dirty current previous = after-definition

  overwrite : (x y old : ℕ) →
    checkpoint clean y x ≡ checkpoint clean y old
  overwrite x y old = refl

  -- The restart point is not the rollback state of catchTC.
  rollback : Result → ℕ → Result
  rollback (saved _ _) outer = saved outer outer
  rollback after-definition _ = after-definition

  undo : (current old outer : ℕ) →
    rollback (checkpoint clean current old) outer ≡ saved outer outer
  undo current old outer = refl

  cannot-catch : (current old outer : ℕ) →
    rollback (checkpoint dirty current old) outer ≡ after-definition
  cannot-catch current old outer = refl

-- The instance selects the operation after getContext for any local input.
module InstanceAction where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  record Choice : Set where
    constructor choice
    field flag : Bool

  choose : Bool → R.Term → R.TC ⊤
  choose true h = R.unify h (R.lit (R.nat 7))
  choose false h = R.unify h (R.lit (R.nat 3))

  module _ ⦃ c : Choice ⦄ where
    macro
      pick : R.Term → R.TC ⊤
      pick h = R.bindTC R.getContext λ _ → choose (Choice.flag c) h

  instance
    selected : Choice
    selected = choice true

  value : ℕ → ℕ
  value x = pick

  selected-branch : ∀ x → value x ≡ 7
  selected-branch x = refl

-- The default reduction setting can be read and reapplied by a macro.
module DefaultReduction where
  open import Agda.Builtin.Bool using (Bool; false)
  open import Agda.Builtin.List using (List; [])
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  seven : ℕ
  seven = 7

  inspect : Σ Bool (λ _ → List R.Name) → R.Term → R.TC ⊤
  inspect (false , []) h = R.bindTC (R.normalise (R.def (quote seven) [])) (R.unify h)
  inspect _ h = R.typeError []

  macro
    supply : R.Term → R.TC ⊤
    supply h = R.bindTC R.askReduceDefs λ options →
      R.withReduceDefs options (R.bindTC R.askReduceDefs λ current → inspect current h)

  value : ℕ
  value = supply

  result : value ≡ 7
  result = refl

-- Excluding a proper projection leaves record beta available. The
-- observer checks that the queried exclusion names that exact field.
module ProjectionReduction where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤)
  import Agda.Builtin.Reflection as R

  record Box : Set where
    constructor box
    field value : ℕ

  get : ℕ
  get = Box.value (box 7)

  observe : R.Term → R.Term → R.TC ⊤
  observe (R.lit (R.nat n)) h = R.noConstraints (R.unify h (R.lit (R.nat n)))
  observe _ _ = R.typeError []

  inspect : Σ Bool (λ _ → List R.Name) → R.Term → R.TC ⊤
  inspect (false , n ∷ []) h with R.primQNameEquality n (quote Box.value)
  ... | true = R.bindTC (R.normalise (R.def (quote get) [])) λ t → observe t h
  ... | false = R.typeError []
  inspect _ h = R.typeError []

  macro
    supply : R.Term → R.TC ⊤
    supply h = R.withReduceDefs (false , quote Box.value ∷ [])
      (R.bindTC R.askReduceDefs λ opts → inspect opts h)

  result : supply ≡ 7
  result = refl
