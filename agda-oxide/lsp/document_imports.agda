{-# OPTIONS --safe --without-K #-}

module document_imports where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

-- A source is represented by its identity. An explicit refusal terminates
-- the ordered search. A missing candidate gives the next root a chance.
data Read : Set where
  missing refused : Read
  loaded : Nat → Read

read : Maybe Nat → Read → Read
read (just snapshot) disk = loaded snapshot
read nothing disk = disk

resolve : List Read → Read
resolve [] = missing
resolve (missing ∷ rest) = resolve rest
resolve (refused ∷ rest) = refused
resolve (loaded snapshot ∷ rest) = loaded snapshot

overlay-wins : ∀ snapshot disk rest →
  resolve (read (just snapshot) disk ∷ rest) ≡ loaded snapshot
overlay-wins snapshot disk rest = refl

closed-reads-disk : ∀ disk rest →
  resolve (read nothing disk ∷ rest) ≡ resolve (disk ∷ rest)
closed-reads-disk disk rest = refl

only-missing-continues : ∀ rest → resolve (missing ∷ rest) ≡ resolve rest
only-missing-continues rest = refl

refusal-stops : ∀ rest → resolve (refused ∷ rest) ≡ refused
refusal-stops rest = refl

-- The disk event is relevant only to a recorded dependency with no overlay.
refresh : Maybe Nat → Bool → Bool
refresh (just _) _ = false
refresh nothing affected = affected

open-file-ignores-disk-event : ∀ snapshot affected →
  refresh (just snapshot) affected ≡ false
open-file-ignores-disk-event snapshot affected = refl

closed-dependency-refreshes : refresh nothing true ≡ true
closed-dependency-refreshes = refl

unrelated-file-ignored : refresh nothing false ≡ false
unrelated-file-ignored = refl

------------------------------------------------------------------------
-- Re-checking after an edit

-- A check reads module texts through the loader and records each path it
-- reads, and nothing else about the session influences it. After an edit
-- to path `c`, `refresh_dependents` re-checks a document only when `c` is
-- among its recorded paths (`affected`). The laws below say that this
-- leaves every document with the verdict a fresh check would give, and
-- that only documents importing `c`, directly or transitively, are
-- re-checked.

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

infixr 4 _,_

data ⊥ : Set where

infix 4 _≢_

_≢_ : Nat → Nat → Set
m ≢ n = m ≡ n → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

data _∈_ (n : Nat) : List Nat → Set where
  here : ∀ {ns} → n ∈ (n ∷ ns)
  there : ∀ {m ns} → n ∈ ns → n ∈ (m ∷ ns)

infixr 5 _++_

_++_ : List Nat → List Nat → List Nat
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

∈-left : ∀ {n} xs ys → n ∈ xs → n ∈ (xs ++ ys)
∈-left (x ∷ xs) ys here = here
∈-left (x ∷ xs) ys (there inside) = there (∈-left xs ys inside)

∈-right : ∀ {n} xs ys → n ∈ ys → n ∈ (xs ++ ys)
∈-right [] ys inside = inside
∈-right (x ∷ xs) ys inside = there (∈-right xs ys inside)

head-∈ : ∀ {p c ps} → p ≡ c → c ∈ (p ∷ ps)
head-∈ refl = here

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero equal = refl
==-sound (suc m) (suc n) equal = cong suc (==-sound m n equal)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

member : Nat → List Nat → Bool
member n [] = false
member n (m ∷ ms) with n == m
... | true = true
... | false = member n ms

member-complete : ∀ n ms → n ∈ ms → member n ms ≡ true
member-complete n (n ∷ ms) here rewrite ==-refl n = refl
member-complete n (m ∷ ms) (there inside) with n == m
... | true = refl
... | false = member-complete n ms inside

not-member : ∀ n ms → member n ms ≡ false → n ∈ ms → ⊥
not-member n ms absent inside with trans (sym absent) (member-complete n ms inside)
... | ()

module Recheck (Text Verdict : Set) where

  -- A check is a program that loads texts by path and ends in a verdict.
  data Check : Set where
    done : Verdict → Check
    load : Nat → (Text → Check) → Check

  -- Running it in a session gives a verdict and the paths it loaded.
  verdict : (Nat → Text) → Check → Verdict
  verdict texts (done v) = v
  verdict texts (load path next) = verdict texts (next (texts path))

  reads : (Nat → Text) → Check → List Nat
  reads texts (done v) = []
  reads texts (load path next) = path ∷ reads texts (next (texts path))

  run : (Nat → Text) → Check → Verdict × List Nat
  run texts check = verdict texts check , reads texts check

  -- Two sessions that differ at most at the edited path.
  Edited : Nat → (Nat → Text) → (Nat → Text) → Set
  Edited c texts texts′ = ∀ path → path ≢ c → texts′ path ≡ texts path

  -- A check that never loaded the edited path runs the same way after it.
  unread-stable : ∀ c texts texts′ check → Edited c texts texts′ →
    (c ∈ reads texts check → ⊥) → run texts′ check ≡ run texts check
  unread-stable c texts texts′ (done v) edited unread = refl
  unread-stable c texts texts′ (load path next) edited unread
    rewrite edited path (λ same → unread (head-∈ same)) =
    cong (λ result → first result) (unread-stable c texts texts′
      (next (texts path)) edited (λ inside → unread (there inside)))
    where
    first : Verdict × List Nat → Verdict × List Nat
    first (v , paths) = v , (path ∷ paths)

  -- The session keeps each open document's last result. After the edit, a
  -- document is re-checked exactly when its recorded paths contain `c`.
  Valid : (Nat → Text) → (Nat → Check) → (Nat → Verdict × List Nat) → Set
  Valid texts program cache = ∀ m → cache m ≡ run texts (program m)

  paths-of : Verdict × List Nat → List Nat
  paths-of (v , paths) = paths

  recheck : Nat → (Nat → Text) → (Nat → Check) → (Nat → Verdict × List Nat) →
    Nat → Verdict × List Nat
  recheck c texts′ program cache m with member c (paths-of (cache m))
  ... | true = run texts′ (program m)
  ... | false = cache m

  -- Re-checking the affected documents gives every document the result a
  -- fresh check of the edited session gives.
  recheck-fresh : ∀ c texts texts′ program cache → Edited c texts texts′ →
    Valid texts program cache →
    Valid texts′ program (recheck c texts′ program cache)
  recheck-fresh c texts texts′ program cache edited valid m
    with member c (paths-of (cache m)) in affected
  ... | true = refl
  ... | false =
    trans (valid m)
      (sym (unread-stable c texts texts′ (program m) edited
        (λ inside → not-member c (paths-of (cache m)) affected
          (recorded inside))))
    where
    recorded : c ∈ reads texts (program m) → c ∈ paths-of (cache m)
    recorded inside rewrite valid m = inside

  ----------------------------------------------------------------------
  -- Only importers are re-checked

  -- A module's check loads its own text and then checks the modules that
  -- text imports, within a nesting bound, before judging the module.
  module Modules (imports : Text → List Nat)
    (judge : Text → List Verdict → Verdict) where

    after : Check → (Verdict → Check) → Check
    after (done v) next = next v
    after (load path k) next = load path (λ text → after (k text) next)

    mutual
      checker : Nat → Nat → Check
      checker zero m = load m (λ text → done (judge text []))
      checker (suc depth) m =
        load m (λ text → each depth (imports text) text [])

      each : Nat → List Nat → Text → List Verdict → Check
      each depth [] text verdicts = done (judge text verdicts)
      each depth (i ∷ is) text verdicts =
        after (checker depth i) (λ v → each depth is text (v ∷ verdicts))

    -- `m` reaches `n` through the imports of the session's texts.
    data Reaches (texts : Nat → Text) : Nat → Nat → Set where
      itself : ∀ {m} → Reaches texts m m
      step : ∀ {m i n} → i ∈ imports (texts m) → Reaches texts i n →
        Reaches texts m n

    -- Every path a check loads satisfies `From`.
    Within : (Nat → Text) → (Nat → Set) → Check → Set
    Within texts From check = ∀ n → n ∈ reads texts check → From n

    within-after : ∀ texts From first next →
      Within texts From first → (∀ v → Within texts From (next v)) →
      Within texts From (after first next)
    within-after texts From (done v) next first rest = rest v
    within-after texts From (load path k) next first rest n here =
      first path here
    within-after texts From (load path k) next first rest n (there inside) =
      within-after texts From (k (texts path)) next
        (λ n′ inner → first n′ (there inner)) rest n inside

    mutual
      checker-reaches : ∀ texts depth m →
        Within texts (Reaches texts m) (checker depth m)
      checker-reaches texts zero m n here = itself
      checker-reaches texts zero m n (there ())
      checker-reaches texts (suc depth) m n here = itself
      checker-reaches texts (suc depth) m n (there inside) =
        each-reaches texts depth m (imports (texts m)) (texts m) []
          (λ i imported → imported) n inside

      each-reaches : ∀ texts depth m is text verdicts →
        (∀ i → i ∈ is → i ∈ imports (texts m)) →
        Within texts (Reaches texts m) (each depth is text verdicts)
      each-reaches texts depth m [] text verdicts imported n ()
      each-reaches texts depth m (i ∷ is) text verdicts imported =
        within-after texts (Reaches texts m) (checker depth i)
          (λ v → each depth is text (v ∷ verdicts))
          (λ n inside → step (imported i here)
            (checker-reaches texts depth i n inside))
          (λ v → each-reaches texts depth m is text (v ∷ verdicts)
            (λ j inside → imported j (there inside)))

    member-sound : ∀ n ms → member n ms ≡ true → n ∈ ms
    member-sound n (m ∷ ms) found with n == m in same
    ... | true rewrite ==-sound n m same = here
    ... | false = there (member-sound n ms found)

    -- So an edit to `c` re-checks only `c` and the modules that import it.
    refreshed-imports : ∀ c texts depth m →
      member c (reads texts (checker depth m)) ≡ true → Reaches texts m c
    refreshed-imports c texts depth m affected =
      checker-reaches texts depth m c (member-sound c _ affected)

-- This is a specification proof about a model. Texts, verdicts, and the
-- judge are abstract. The loader's search roots, overlays, refusals, and
-- budgets (`Exhausted` dependencies, which re-check on any change) are
-- outside it, and it assumes a check reads nothing but the texts it
-- records. `sync_recheck_test.ml` compares re-checks after random edits with a
-- fresh session. Neither is a refinement proof of `Sync.refresh_dependents`.
