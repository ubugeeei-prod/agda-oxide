{-# OPTIONS --safe --without-K #-}
module elab_checkpoints where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)

------------------------------------------------------------------------
-- Resuming a check of a module's top level (`Elab_checkpoints`)
--
-- A model of the root module's check: its declarations are checked in
-- order by `step`, which also reads what the check computed from the
-- whole file before the first declaration, `whole`. A checkpoint after
-- `k` declarations is the state after them. A check of another file
-- may continue from it when the new file starts with the same `k`
-- declarations and `whole` agrees: then the continued check ends in
-- the state a check from the start ends in. This is a specification
-- proof about the model, not a refinement proof of the OCaml code: the
-- implementation establishes the two hypotheses by comparing bytes,
-- tokens, and declarations before the boundary and the top level's
-- fixities, POLARITY pragmas, queued syntax declarations, and checks
-- of options, and it copies the state so that one checkpoint serves
-- any number of checks.

module Resume {Decl Whole State : Set}
  (whole : List Decl → Whole)
  (start : Whole → State)
  (step : Whole → State → Decl → State) where

  _++_ : List Decl → List Decl → List Decl
  [] ++ later = later
  (d ∷ ds) ++ later = d ∷ (ds ++ later)

  run : Whole → State → List Decl → State
  run w s [] = s
  run w s (d ∷ ds) = run w (step w s d) ds

  check : List Decl → State
  check ds = run (whole ds) (start (whole ds)) ds

  record Checkpoint : Set where
    field
      before : List Decl
      context : Whole
      state : State

  -- The checkpoint after `before` in a check of `before ++ after`.
  take : List Decl → List Decl → Checkpoint
  take before after = record
    { before = before
    ; context = whole (before ++ after)
    ; state = run (whole (before ++ after)) (start (whole (before ++ after))) before
    }

  run-++ : ∀ w s before after → run w s (before ++ after) ≡ run w (run w s before) after
  run-++ w s [] after = refl
  run-++ w s (d ∷ ds) after = run-++ w (step w s d) ds after

  resume : Checkpoint → List Decl → State
  resume c rest = run (Checkpoint.context c) (Checkpoint.state c) rest

  -- A new file that keeps the declarations before the checkpoint and
  -- what the check reads from the whole file: resuming equals checking
  -- the new file from the start.
  resume-fresh : ∀ before after rest →
    whole (before ++ rest) ≡ whole (before ++ after) →
    resume (take before after) rest ≡ check (before ++ rest)
  resume-fresh before after rest same rewrite same =
    sym (run-++ (whole (before ++ after)) (start (whole (before ++ after))) before rest)
    where
      sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
      sym refl = refl

------------------------------------------------------------------------
-- Searches of the whole text
--
-- Some steps search the whole source text and charge for its length,
-- such as an import's search for names that warn on use. The steps a
-- check took before a checkpoint are then what the declarations took on
-- their own, `base`, plus what the searches took in the checkpoint's
-- text. A resumed check repeats each search on its own text and charges
-- the difference, and a checkpoint that a resumed check takes records the
-- charges of its own text. Resuming from a checkpoint of any generation
-- therefore starts with the steps of a check of its text from the start.

module Searches (Text : Set) (charge : Text → Nat) where

  record Taken : Set where
    field
      base : Nat
      text : Text
      steps : Nat

  -- What a check of `text` from the start has taken at the boundary.
  fresh : Nat → Text → Nat
  fresh base text = base + charge text

  taken : Nat → Text → Taken
  taken base text = record { base = base ; text = text ; steps = fresh base text }

  -- Repeating the search on `next` changes the charge from that of the
  -- checkpoint's own text to that of `next`.
  resumed : Taken → Text → Taken
  resumed c next = record
    { base = Taken.base c ; text = next ; steps = Taken.base c + charge next }

  consistent : Taken → Set
  consistent c = Taken.steps c ≡ fresh (Taken.base c) (Taken.text c)

  taken-consistent : ∀ base text → consistent (taken base text)
  taken-consistent base text = refl

  resumed-consistent : ∀ c next → consistent (resumed c next)
  resumed-consistent c next = refl

  -- Every generation stays consistent, so a resumed check's steps are
  -- those of a check from the start, whatever texts came between.
  generations : Taken → List Text → Taken
  generations c [] = c
  generations c (next ∷ later) = generations (resumed c next) later

  generations-consistent : ∀ c texts → consistent c → consistent (generations c texts)
  generations-consistent c [] ok = ok
  generations-consistent c (next ∷ later) ok =
    generations-consistent (resumed c next) later (resumed-consistent c next)

  generations-fresh : ∀ base text texts last →
    Taken.steps (resumed (generations (taken base text) texts) last)
      ≡ fresh base last
  generations-fresh base text texts last = base-kept (taken base text) texts
    where
      base-kept : ∀ c texts →
        Taken.steps (resumed (generations c texts) last) ≡ fresh (Taken.base c) last
      base-kept c [] = refl
      base-kept c (next ∷ later) = base-kept (resumed c next) later

------------------------------------------------------------------------
-- Budgets
--
-- The root's fuel only decreases while it checks, and an import has a
-- budget of its own. A check from the start with budget `budget` reaches
-- the boundary exactly when the steps before it and every import fit,
-- and then has `budget - steps` left, which is the fuel a resumed check
-- starts with. A budget that does not fit is checked from the start.

module Budget where
  data _≤_ : Nat → Nat → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  _∸_ : Nat → Nat → Nat
  m ∸ zero = m
  zero ∸ suc n = zero
  suc m ∸ suc n = m ∸ n

  left-over : ∀ {steps budget} → steps ≤ budget → (budget ∸ steps) + steps ≡ budget
  left-over {zero} {budget} z≤n = plus-zero budget
    where
      plus-zero : ∀ n → (n ∸ zero) + zero ≡ n
      plus-zero zero = refl
      plus-zero (suc n) = cong suc (plus-zero n)
        where
          cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
          cong f refl = refl
  left-over {suc steps} {suc budget} (s≤s fits) =
    trans (plus-suc (budget ∸ steps) steps) (cong suc (left-over fits))
    where
      cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
      cong f refl = refl
      trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
      trans refl refl = refl
      plus-suc : ∀ m n → m + suc n ≡ suc (m + n)
      plus-suc zero n = refl
      plus-suc (suc m) n = cong suc (plus-suc m n)

  -- The fuel left plus the steps taken is the budget, as for a check
  -- from the start that reached the boundary.
  resumed-fuel : ∀ steps budget → steps ≤ budget →
    Σ Nat (λ fuel → fuel + steps ≡ budget)
  resumed-fuel steps budget fits = (budget ∸ steps , left-over fits)
