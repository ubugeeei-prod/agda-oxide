{-# OPTIONS --safe --without-K #-}

module warnings where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import warnings_names public using (module Names)

------------------------------------------------------------------------
-- The warning mode of a module

-- A mode enables a set of warnings, as a predicate on their names, and says
-- whether enabled warnings are errors.

module _ (Name : Set) (isError : Name → Bool) (_≟_ : Name → Name → Bool) where

  record Mode : Set where
    constructor mode
    field
      enabled : Name → Bool
      asErrors : Bool

  open Mode using (enabled; asErrors)

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  fatal : Mode → Name → Bool
  fatal m w = asErrors m ∧ enabled m w

  -- The -W updates: the error switch, the named sets, and one warning added
  -- or removed. Removing a warning that is an error is refused.
  data Update : Set where
    error noerror : Update
    set : (Name → Bool) → Update
    add remove : Name → Update

  if_then_else_ : {A : Set} → Bool → A → A → A
  if true then a else _ = a
  if false then _ else b = b

  apply : Update → Mode → Mode
  apply error m = mode (enabled m) true
  apply noerror m = mode (enabled m) false
  apply (set s) m = mode s (asErrors m)
  apply (add w) m = mode (λ v → if v ≟ w then true else enabled m v) (asErrors m)
  apply (remove w) m =
    if isError w then m
    else mode (λ v → if v ≟ w then false else enabled m v) (asErrors m)

  -- [noerror] makes no warning fatal, whatever was enabled.
  noerror-harmless : ∀ m w → fatal (apply noerror m) w ≡ false
  noerror-harmless m w = refl

  -- Removing an error warning leaves the mode unchanged: Agda reports the
  -- attempt as a WarningProblem instead.
  remove-error : ∀ m w → isError w ≡ true → apply (remove w) m ≡ m
  remove-error m w p rewrite p = refl

  -- Under error mode a warning stops the check exactly when it is enabled.
  fatal-enabled : ∀ m w → asErrors m ≡ true → fatal m w ≡ enabled m w
  fatal-enabled m w p rewrite p = refl

  ----------------------------------------------------------------------
  -- Which raised warnings reject a module

  -- A check is a sequence of events: an option pragma applies an update to
  -- the mode, and the checker raises a warning under the mode in force at
  -- that point, as `Session.warn` and Agda's `warning` do. A fatal warning
  -- stops the check. Any other warning is kept, and a kept warning that is
  -- an error (Agda's `errorWarnings`, the non-fatal errors) rejects the
  -- module when the check ends.
  --
  -- With a fixed mode, `rejects-under-error` and `rejects-without-error`
  -- prove that under --warning=error the rejecting warnings are exactly the
  -- enabled ones, and that without it they are exactly the error warnings.
  -- `ErrorsOn` says that a mode enables every error warning. Every -W
  -- update keeps it when its named sets do (`apply-errors-on`), so
  -- --warning=error keeps every error warning an error and turns exactly
  -- the enabled benign warnings into errors (`benign-under-error`).
  --
  -- The model omits the options that conform warnings to themselves, such
  -- as --allow-unsolved-metas, which may disable error warnings; where
  -- warnings are raised; and which warnings are shown. It is a
  -- specification proof, not a proof about `warnings.ml` or `session.ml`.

  data Event : Set where
    option : Update → Event
    raise : Name → Event

  data Outcome : Set where
    stopped : Name → Outcome
    finished : List Name → Outcome

  keep : Name → Outcome → Outcome
  keep w (stopped v) = stopped v
  keep w (finished ws) = finished (w ∷ ws)

  run : Mode → List Event → Outcome
  run m [] = finished []
  run m (option u ∷ es) = run (apply u m) es
  run m (raise w ∷ es) = if fatal m w then stopped w else keep w (run m es)

  _∨_ : Bool → Bool → Bool
  true ∨ _ = true
  false ∨ b = b

  any : (Name → Bool) → List Name → Bool
  any p [] = false
  any p (w ∷ ws) = p w ∨ any p ws

  rejected : Outcome → Bool
  rejected (stopped _) = true
  rejected (finished ws) = any isError ws

  -- The warnings a check raises when no option changes the mode.
  raises : List Name → List Event
  raises [] = []
  raises (w ∷ ws) = raise w ∷ raises ws

  ErrorsOn : Mode → Set
  ErrorsOn m = ∀ w → isError w ≡ true → enabled m w ≡ true

  -- Under --warning=error the module is rejected exactly when an enabled
  -- warning is raised.
  rejects-under-error : ∀ m → asErrors m ≡ true → ErrorsOn m → ∀ ws →
    rejected (run m (raises ws)) ≡ any (enabled m) ws
  rejects-under-error (mode en .true) refl on [] = refl
  rejects-under-error (mode en .true) refl on (w ∷ ws) with en w in e | isError w in r
  ... | true | _ = refl
  ... | false | true = absurd-bool (on w r) e
    where
      absurd-bool : ∀ {A : Set} {b : Bool} → b ≡ true → b ≡ false → A
      absurd-bool refl ()
  ... | false | false =
    step (run (mode en true) (raises ws)) (rejects-under-error (mode en true) refl on ws)
    where
      step : ∀ o → rejected o ≡ any en ws → rejected (keep w o) ≡ any en ws
      step (stopped _) q = q
      step (finished vs) q rewrite r = q

  -- Without it, exactly when an error warning is raised.
  rejects-without-error : ∀ m → asErrors m ≡ false → ∀ ws →
    rejected (run m (raises ws)) ≡ any isError ws
  rejects-without-error (mode en .false) refl [] = refl
  rejects-without-error (mode en .false) refl (w ∷ ws) =
    step (run (mode en false) (raises ws)) (rejects-without-error (mode en false) refl ws)
    where
      step : ∀ o → rejected o ≡ any isError ws → rejected (keep w o) ≡ (isError w ∨ any isError ws)
      step (stopped _) q with isError w
      ... | true = refl
      ... | false = q
      step (finished vs) q with isError w
      ... | true = refl
      ... | false = q

  -- A benign warning is fatal under --warning=error exactly when it is
  -- enabled, and an error warning always is.
  benign-under-error : ∀ m → asErrors m ≡ true → ∀ w → fatal m w ≡ enabled m w
  benign-under-error (mode en .true) refl w = refl

  error-under-error : ∀ m → asErrors m ≡ true → ErrorsOn m → ∀ w → isError w ≡ true →
    fatal m w ≡ true
  error-under-error (mode en .true) refl on w r = on w r

  -- The -W updates keep every error warning enabled, provided the named
  -- sets they install do (Agda's `all`, `warn`, and `ignore` all contain
  -- `errorWarnings`).
  apply-errors-on : (∀ a b → (a ≟ b) ≡ true → a ≡ b) → ∀ u m → ErrorsOn m →
    (∀ s → u ≡ set s → ∀ w → isError w ≡ true → s w ≡ true) → ErrorsOn (apply u m)
  apply-errors-on sound error m on _ = on
  apply-errors-on sound noerror m on _ = on
  apply-errors-on sound (set s) m on sets = sets s refl
  apply-errors-on sound (add v) m on _ w r with w ≟ v
  ... | true = refl
  ... | false = on w r
  apply-errors-on sound (remove v) m on _ w r with isError v in ev
  ... | true = on w r
  ... | false with w ≟ v in wv
  ...   | false = on w r
  ...   | true = absurd-bool (trans (sym (same w v wv)) r) ev
    where
      absurd-bool : ∀ {A : Set} {b : Bool} → b ≡ true → b ≡ false → A
      absurd-bool refl ()
      sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
      sym refl = refl
      trans : ∀ {x y z : Bool} → x ≡ y → y ≡ z → x ≡ z
      trans refl q = q
      same : ∀ a b → (a ≟ b) ≡ true → isError a ≡ isError b
      same a b q with sound a b q
      ... | refl = refl
