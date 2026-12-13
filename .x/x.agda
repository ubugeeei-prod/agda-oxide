{-# OPTIONS --safe --without-K #-}

module x where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Test commands choose proposal mode explicitly. An inherited setting has
-- no effect on the child environment selected by the command.
data TestCommand : Set where
  test collect : TestCommand

proposals : TestCommand → Bool → Bool
proposals test inherited = false
proposals collect inherited = true

regular-read-only : (inherited : Bool) → proposals test inherited ≡ false
regular-read-only inherited = refl

-- A task is a plan: argument vectors run one after another, each as a child
-- process. The first child that fails ends the task with that child's status.

------------------------------------------------------------------------
-- One child

data Ended : Set where
  exited signaled : ℕ → Ended

-- The status a task takes from a child: a signal counts as failure 1.
status : Ended → ℕ
status (exited code) = code
status (signaled signal) = 1

-- Only a child that exits with zero lets the task go on.
status-zero : ∀ e → status e ≡ 0 → e ≡ exited 0
status-zero (exited zero) p = refl
status-zero (exited (suc code)) ()
status-zero (signaled signal) ()

------------------------------------------------------------------------
-- A plan stops at the first failure and keeps its status

Argv : Set
Argv = List ℕ

-- The status each argument vector ends with when it is run.
World : Set
World = Argv → ℕ

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The exit status of the task.
run : World → List Argv → ℕ
run w [] = 0
run w (c ∷ cs) with w c
... | zero = run w cs
... | suc n = suc n

-- The argument vectors that are actually started.
started : World → List Argv → List Argv
started w [] = []
started w (c ∷ cs) with w c
... | zero = c ∷ started w cs
... | suc n = c ∷ []

infixr 5 _∷_

data All (P : Argv → Set) : List Argv → Set where
  [] : All P []
  _∷_ : ∀ {c cs} → P c → All P cs → All P (c ∷ cs)

Passes : World → Argv → Set
Passes w c = w c ≡ 0

-- The task fails with the status of the first failing child, whatever the
-- plan holds after it …
run-failure : ∀ w pre c post {n} → All (Passes w) pre → w c ≡ suc n →
  run w (pre ++ c ∷ post) ≡ suc n
run-failure w [] c post [] fails rewrite fails = refl
run-failure w (p ∷ pre) c post (ok ∷ oks) fails rewrite ok =
  run-failure w pre c post oks fails

-- … everything before it ran in plan order, and nothing after it starts.
started-failure : ∀ w pre c post {n} → All (Passes w) pre → w c ≡ suc n →
  started w (pre ++ c ∷ post) ≡ pre ++ c ∷ []
started-failure w [] c post [] fails rewrite fails = refl
started-failure w (p ∷ pre) c post (ok ∷ oks) fails
  rewrite ok | started-failure w pre c post oks fails = refl

-- When every child passes, the whole plan runs in order and the task exits
-- with zero.
run-success : ∀ w cs → All (Passes w) cs → run w cs ≡ 0
run-success w [] [] = refl
run-success w (c ∷ cs) (ok ∷ oks) rewrite ok = run-success w cs oks

started-success : ∀ w cs → All (Passes w) cs → started w cs ≡ cs
started-success w [] [] = refl
started-success w (c ∷ cs) (ok ∷ oks)
  rewrite ok | started-success w cs oks = refl

-- A task never reports success unless every child in its plan passed.
run-zero : ∀ w cs → run w cs ≡ 0 → All (Passes w) cs
run-zero w [] p = []
run-zero w (c ∷ cs) p with w c in eq
run-zero w (c ∷ cs) p | zero = eq ∷ run-zero w cs p
run-zero w (c ∷ cs) () | suc n

-- `--plan` prints each argument vector instead of starting it and treats it
-- as passed, so it lists the complete plan in order and exits with zero.
printed : World
printed c = 0

printed-passes : ∀ cs → All (Passes printed) cs
printed-passes [] = []
printed-passes (c ∷ cs) = refl ∷ printed-passes cs

plan-complete : ∀ cs → started printed cs ≡ cs
plan-complete cs = started-success printed cs (printed-passes cs)

plan-status : ∀ cs → run printed cs ≡ 0
plan-status cs = run-success printed cs (printed-passes cs)

------------------------------------------------------------------------
-- Global options

data Flag : Set where
  plan system : Flag

record Mode : Set where
  constructor mode
  field
    dry : Bool   -- print the plan instead of running it
    host : Bool  -- use the caller's environment

open Mode using (host)

apply : Flag → Mode → Mode
apply plan (mode d h) = mode true h
apply system (mode d h) = mode d true

-- Leading options are read from left to right.
options : List Flag → Mode → Mode
options [] m = m
options (f ∷ fs) m = options fs (apply f m)

apply-comm : ∀ a b m → apply b (apply a m) ≡ apply a (apply b m)
apply-comm plan plan m = refl
apply-comm plan system m = refl
apply-comm system plan m = refl
apply-comm system system m = refl

-- Swapping two neighbouring options anywhere changes nothing, so every
-- ordering of the same options selects the same mode.
options-swap : ∀ pre a b post m →
  options (pre ++ a ∷ b ∷ post) m ≡ options (pre ++ b ∷ a ∷ post) m
options-swap [] a b post m rewrite apply-comm a b m = refl
options-swap (f ∷ pre) a b post m = options-swap pre a b post (apply f m)

-- An option, once given, stays in force whatever follows it.
options-host : ∀ fs m → host m ≡ true → host (options fs m) ≡ true
options-host [] m p = p
options-host (plan ∷ fs) (mode d h) p = options-host fs (mode true h) p
options-host (system ∷ fs) (mode d h) p = options-host fs (mode d true) refl

options-system : ∀ pre post m → host (options (pre ++ system ∷ post) m) ≡ true
options-system [] post (mode d h) = options-host post (mode d true) refl
options-system (f ∷ pre) post m = options-system pre post (apply f m)

-- Whether x re-executes itself inside the pinned Nix shell: only when it runs
-- for real, was not told to stay, is not inside already, and finds Nix.
enters-nix : Mode → (inside found : Bool) → Bool
enters-nix (mode false false) false true = true
enters-nix m inside found = false

host-avoids-nix : ∀ m inside found → host m ≡ true →
  enters-nix m inside found ≡ false
host-avoids-nix (mode false true) inside found p = refl
host-avoids-nix (mode true true) inside found p = refl

-- `--system`, wherever it stands among the options, never invokes Nix …
system-avoids-nix : ∀ pre post m inside found →
  enters-nix (options (pre ++ system ∷ post) m) inside found ≡ false
system-avoids-nix pre post m inside found =
  host-avoids-nix (options (pre ++ system ∷ post) m) inside found
    (options-system pre post m)

-- … and neither does printing a plan.
plan-avoids-nix : ∀ h inside found → enters-nix (mode true h) inside found ≡ false
plan-avoids-nix h inside found = refl

-- The wrappers can reuse a native binary when the source is no newer.
uses-cache : (available source-newer : Bool) → Bool
uses-cache true false = true
uses-cache available source-newer = false

stale-cache-is-bypassed : ∀ available → uses-cache available true ≡ false
stale-cache-is-bypassed true = refl
stale-cache-is-bypassed false = refl

-- A child is modelled as a pure function from its argument vector to a
-- status. This does not prove which vectors each task plans, that a task which
-- probes a command and branches on its status is such a plan, that arguments
-- reach the child unchanged, or that the wrappers read timestamps correctly.
-- The executable cases cover real processes.
