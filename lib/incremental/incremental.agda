{-# OPTIONS --safe --without-K #-}

module incremental where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A query cell caches a result together with the revision at which that
-- result last changed. A dependent remembers the stamp it saw and runs again
-- only if the stamp has moved. The laws below say why that is enough.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 4 _≢_

_≢_ : ℕ → ℕ → Set
m ≢ n = m ≡ n → ⊥

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} →
  x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

------------------------------------------------------------------------
-- Cells and dependencies

record Cell : Set where
  constructor cell
  field
    value : ℕ -- the cached result
    changed : ℕ -- the revision of its last change

open Cell using (value; changed)

-- A recomputed result is compared with the cached one before it is stored.
-- An equal result keeps the old cell; a different one is stamped with the
-- current revision.
publish : (revision : ℕ) (previous : Cell) (result : ℕ) → Cell
publish r c n with n == value c
... | true = c
... | false = cell n r

-- One recorded dependency: the cell as the dependent last read it, and the
-- cell now. The engine keeps only the stamp of the first; its value is here
-- to state what the stamp stands for.
record Edge : Set where
  constructor edge
  field
    seen now : Cell

open Edge using (seen; now)

unchanged : Edge → Bool
unchanged e = changed (now e) == changed (seen e)

all-unchanged : List Edge → Bool
all-unchanged [] = true
all-unchanged (e ∷ es) = unchanged e ∧ all-unchanged es

-- The stamp protocol for one dependency: equal stamps, equal values.
Faithful : Edge → Set
Faithful e =
  changed (now e) ≡ changed (seen e) → value (now e) ≡ value (seen e)

data All (P : Edge → Set) : List Edge → Set where
  ∅ : All P []
  _▸_ : ∀ {e es} → P e → All P es → All P (e ∷ es)

------------------------------------------------------------------------
-- Publishing a result

-- Readers always see the new result: backdating is invisible in values.
publish-value : ∀ r c n → value (publish r c n) ≡ n
publish-value r c n with n == value c in same
... | true = sym (==-sound n (value c) same)
... | false = refl

-- Backdating: recomputing to an equal result leaves value and stamp alone.
publish-backdates : ∀ r c → publish r c (value c) ≡ c
publish-backdates r c rewrite ==-refl (value c) = refl

-- Publishing keeps the protocol: a stamp that did not move means the value
-- did not move. This needs the old stamp to differ from the revision now
-- running, because a cell is recomputed at most once per revision.
publish-faithful : ∀ r v s n → s ≢ r →
  Faithful (edge (cell v s) (publish r (cell v s) n))
publish-faithful r v s n older same with n == v
... | true = refl
... | false = ⊥-elim (older (sym same))

-- A dependency that was not touched keeps it trivially.
untouched-faithful : ∀ c → Faithful (edge c c)
untouched-faithful c same = refl

------------------------------------------------------------------------
-- Validating a dependent

-- When every stamp is where the dependent left it, every value is too …
unchanged-values : ∀ es → All Faithful es → all-unchanged es ≡ true →
  map (λ e → value (now e)) es ≡ map (λ e → value (seen e)) es
unchanged-values [] ∅ p = refl
unchanged-values (e ∷ es) (faithful ▸ rest) p with unchanged e in same
... | true =
  cong₂ _∷_ (faithful (==-sound _ _ same)) (unchanged-values es rest p)

-- … so the cached result is the one a recomputation would produce, for any
-- pure function of the dependencies. Skipping the recomputation is sound.
reuse-correct : ∀ (f : List ℕ → ℕ) es cached → All Faithful es →
  all-unchanged es ≡ true →
  cached ≡ f (map (λ e → value (seen e)) es) →
  cached ≡ f (map (λ e → value (now e)) es)
reuse-correct f es cached faithful p correct =
  trans correct (sym (cong f (unchanged-values es faithful p)))

-- Early cutoff: if every dependency was recomputed but came out equal, the
-- dependent validates as unchanged and does not run.
republish : ℕ → Cell → Edge
republish r c = edge c (publish r c (value c))

republish-unchanged : ∀ r c → unchanged (republish r c) ≡ true
republish-unchanged r c =
  trans (cong (λ d → changed d == changed c) (publish-backdates r c))
    (==-refl (changed c))

cutoff : ∀ r cs → all-unchanged (map (republish r) cs) ≡ true
cutoff r [] = refl
cutoff r (c ∷ cs) rewrite republish-unchanged r c = cutoff r cs

-- The membership memo may record the same dependency twice. A repeated edge
-- does not change the verdict.
duplicate-safe : ∀ e es → all-unchanged (e ∷ e ∷ es) ≡ all-unchanged (e ∷ es)
duplicate-safe e es with unchanged e
... | true = refl
... | false = refl

------------------------------------------------------------------------
-- Budgets

-- A chain of derived queries that ends in a cached answer. Each visit costs
-- one step and each unverified derived query one level of depth.
data Path : Set where
  answer : ℕ → Path
  follow : Path → Path

evaluate : Path → ℕ
evaluate (answer n) = n
evaluate (follow p) = evaluate p

bounded : (steps depth : ℕ) → Path → Maybe ℕ
bounded zero d p = nothing
bounded (suc s) d (answer n) = just n
bounded (suc s) zero (follow p) = nothing
bounded (suc s) (suc d) (follow p) = bounded s d p

-- A budget can refuse an answer but cannot change it …
bounded-sound : ∀ s d p {n} → bounded s d p ≡ just n → n ≡ evaluate p
bounded-sound (suc s) d (answer n) refl = refl
bounded-sound (suc s) (suc d) (follow p) q = bounded-sound s d p q

-- … and without depth no derived query is entered, whatever the step budget.
bounded-no-depth : ∀ s p → bounded s zero (follow p) ≡ nothing
bounded-no-depth zero p = refl
bounded-no-depth (suc s) p = refl

-- These are the two inductive steps of the engine's argument: one publish
-- and one validation. The section on histories below extends one edge
-- across many revisions, and the last section refreshes a whole graph in
-- dependency order. It takes "recomputed at
-- most once per revision" as the hypothesis s ≢ r.
-- Dependency capture, dynamic dependency sets, cycles, and the
-- mutable cells of the OxCaml engine are covered by its tests only;
-- exceptions are modelled in the last section. This is not a refinement
-- proof of that code.

------------------------------------------------------------------------
-- A failed evaluation leaves no trace

-- `ensure` on a derived query that is not verified at the current revision
-- first checks the depth budget, then validates the recorded dependencies,
-- and recomputes when one moved. Every dependency read and the computation
-- may raise: resource exhaustion, a cycle, or an exception of the callback.
-- `Fun.protect` then clears `running` and restores `depth`, and the query's
-- value, change stamp, dependencies, and verification stamp are written only
-- after the computation returns. The model gives a query its stored state,
-- takes the outcome of validation and of the computation as inputs, and
-- proves that a failure changes neither the query nor the depth, so a retry
-- behaves exactly as the first attempt and a failed check is never cached
-- as a success. Dependency reads, the step counter, and the reader are not
-- modelled.

record Query : Set where
  constructor query
  field
    stored : Maybe Cell -- `value` with `changed_at`; nothing before a run
    verified : Maybe ℕ -- `verified_at`; nothing for -1
    recorded : List ℕ -- the dependencies, abstractly

open Query using (verified)

data Outcome : Set where
  failed : Outcome
  answered : ℕ → Outcome

record After : Set where
  constructor after
  field
    outcome : Outcome
    state : Query
    depth : ℕ

open After using (outcome; state; depth)

-- What `ensure` observes beyond the query: the dependency check either
-- raised or answered whether every stamp is where it was, and the
-- computation either raised or returned a result and its dependencies.
data Checked : Set where
  check-raised : Checked
  checked : Bool → Checked

data Run : Set where
  run-raised : Run
  ran : ℕ → List ℕ → Run

-- The recomputation publishes through `publish`: an equal result keeps its
-- cell, so its change stamp is backdated.
recompute : (revision depth : ℕ) → Query → Run → After
recompute revision depth q run-raised = after failed q depth
recompute revision depth (query nothing verified recorded) (ran result deps) =
  after (answered result) (query (just (cell result revision)) (just revision) deps)
    depth
recompute revision depth (query (just previous) verified recorded) (ran result deps) =
  after (answered result)
    (query (just (publish revision previous result)) (just revision) deps) depth

reuse : (revision depth : ℕ) → Query → Checked → Run → After
reuse revision depth q check-raised run = after failed q depth
reuse revision depth (query (just previous) verified recorded) (checked true) run =
  after (answered (value previous))
    (query (just previous) (just revision) recorded) depth
reuse revision depth (query nothing verified recorded) (checked true) run =
  recompute revision depth (query nothing verified recorded) run
reuse revision depth q (checked false) run = recompute revision depth q run

-- `ensure` for a derived query that is not verified at `revision`.
ensure : (revision depth max-depth : ℕ) → Query → Checked → Run → After
ensure revision depth max-depth q check run with depth == max-depth
... | true = after failed q depth
... | false = reuse revision depth q check run

-- A failure leaves the query as it was …
reuse-failed : ∀ r d q c u → outcome (reuse r d q c u) ≡ failed →
  state (reuse r d q c u) ≡ q
reuse-failed r d q check-raised u p = refl
reuse-failed r d (query (just previous) v rs) (checked true) u ()
reuse-failed r d (query nothing v rs) (checked true) run-raised p = refl
reuse-failed r d (query nothing v rs) (checked true) (ran x ds) ()
reuse-failed r d (query nothing v rs) (checked false) run-raised p = refl
reuse-failed r d (query (just c) v rs) (checked false) run-raised p = refl
reuse-failed r d (query nothing v rs) (checked false) (ran x ds) ()
reuse-failed r d (query (just c) v rs) (checked false) (ran x ds) ()

ensure-failed : ∀ r d m q c u → outcome (ensure r d m q c u) ≡ failed →
  state (ensure r d m q c u) ≡ q
ensure-failed r d m q c u p with d == m
... | true = refl
... | false = reuse-failed r d q c u p

-- … and every outcome restores the depth.
recompute-depth : ∀ r d q u → depth (recompute r d q u) ≡ d
recompute-depth r d q run-raised = refl
recompute-depth r d (query nothing v rs) (ran x ds) = refl
recompute-depth r d (query (just c) v rs) (ran x ds) = refl

reuse-depth : ∀ r d q c u → depth (reuse r d q c u) ≡ d
reuse-depth r d q check-raised u = refl
reuse-depth r d (query (just c) v rs) (checked true) u = refl
reuse-depth r d (query nothing v rs) (checked true) u = recompute-depth r d _ u
reuse-depth r d (query nothing v rs) (checked false) u = recompute-depth r d _ u
reuse-depth r d (query (just c) v rs) (checked false) u = recompute-depth r d _ u

ensure-depth : ∀ r d m q c u → depth (ensure r d m q c u) ≡ d
ensure-depth r d m q c u with d == m
... | true = refl
... | false = reuse-depth r d q c u

-- So a retry after a failure, with whatever the dependencies and the
-- computation do then, is the same as a first attempt.
retry : ∀ r d m q c u → outcome (ensure r d m q c u) ≡ failed →
  ∀ m′ c′ u′ →
  ensure r (depth (ensure r d m q c u)) m′ (state (ensure r d m q c u)) c′ u′ ≡
  ensure r d m′ q c′ u′
retry r d m q c u p m′ c′ u′
  rewrite ensure-failed r d m q c u p | ensure-depth r d m q c u = refl

nothing≢just : ∀ {x : ℕ} → nothing ≡ just x → ⊥
nothing≢just ()

-- A query left unverified is marked verified only by an answer: a failed
-- check never leaves a stamp that a later read would take as success.
verified-answered : ∀ r d m q c u → verified q ≡ nothing →
  verified (state (ensure r d m q c u)) ≡ just r →
  outcome (ensure r d m q c u) ≡ failed → ⊥
verified-answered r d m q c u fresh marked fails =
  nothing≢just (trans (sym fresh)
    (trans (cong verified (sym (ensure-failed r d m q c u fails))) marked))

------------------------------------------------------------------------
-- Stamps stay faithful across any number of revisions

-- `publish-faithful` covers one recomputation. Between two reads by a
-- dependent, a dependency may be recomputed, or an input set, in many
-- revisions. Each run publishes through `publish` (`set` compares and
-- stamps the same way) at a revision later than the cell's last change,
-- because revisions only grow and a cell is stamped only with the revision
-- running. The model records that sequence as a history from the cell the
-- dependent saw to the cell now, and proves that every history keeps the
-- edge faithful: the cell is either the one seen or carries a later stamp.
-- So a dependent that finds every stamp where it left it may reuse its
-- result after any history of its dependencies. The revision order is an
-- input here (the hypothesis `changed c < r`); the model does not derive it
-- from the engine's counter, and it covers the edges of one dependent, not
-- the recursive refresh of a whole graph.

infix 4 _≤_ _<_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s p) = <-irrefl p

≡-≤ : ∀ {l m n} → l ≡ m → m ≤ n → l ≤ n
≡-≤ refl p = p

-- The recomputations of one cell after a dependent read it.
data History : Cell → Cell → Set where
  done : ∀ {c} → History c c
  rerun : ∀ {c d} r n → changed c < r → History (publish r c n) d → History c d

-- The cell now is the one seen, or it changed after the dependent saw it.
data Since (seen now : Cell) : Set where
  same : now ≡ seen → Since seen now
  later : changed seen < changed now → Since seen now

-- A publish keeps that relation.
publish-since : ∀ seen c r n → changed c < r → Since seen c → Since seen (publish r c n)
publish-since seen c r n fresh before with n == value c
... | true = before
publish-since seen c r n fresh (same refl) | false = later fresh
publish-since seen c r n fresh (later older) | false =
  later (≤-trans older (≤-step′ fresh))
  where
  ≤-step′ : ∀ {m n} → suc m ≤ n → m ≤ n
  ≤-step′ (s≤s p) = ≤-step p

history-since : ∀ seen c d → History c d → Since seen c → Since seen d
history-since seen c c done before = before
history-since seen c d (rerun r n fresh rest) before =
  history-since seen (publish r c n) d rest (publish-since seen c r n fresh before)

-- Hence every history keeps the edge faithful.
history-faithful : ∀ seen now → History seen now → Faithful (edge seen now)
history-faithful seen now history stamped
  with history-since seen seen now history (same refl)
... | same refl = refl
... | later newer = ⊥-elim (<-irrefl (≡-≤ (cong suc stamped) newer))

-- A dependent whose every dependency has a history since it read them may
-- reuse its cached result when every stamp is unchanged.
data Histories : List Edge → Set where
  ∅ : Histories []
  _▸_ : ∀ {e es} → History (seen e) (now e) → Histories es → Histories (e ∷ es)

histories-faithful : ∀ es → Histories es → All Faithful es
histories-faithful [] ∅ = ∅
histories-faithful (edge s n ∷ es) (h ▸ hs) = history-faithful s n h ▸ histories-faithful es hs

reuse-after-histories : ∀ (f : List ℕ → ℕ) es cached → Histories es →
  all-unchanged es ≡ true →
  cached ≡ f (map (λ e → value (seen e)) es) →
  cached ≡ f (map (λ e → value (now e)) es)
reuse-after-histories f es cached hs =
  reuse-correct f es cached (histories-faithful es hs)

------------------------------------------------------------------------
-- Refreshing a whole graph gives the from-scratch values

-- The sections above cover one dependent's edges. Here a graph of inputs
-- and derived queries, numbered in dependency order, is refreshed at a
-- revision r: each input publishes its new value, and each derived query,
-- after its dependencies, reuses its cell when every dependency's stamp is
-- unchanged and otherwise publishes its function of the new dependency
-- values. The engine's memo of seen stamps is the dependencies' cells at
-- the previous refresh. The model proves that if every derived cell held
-- its function of its dependencies' cells and every stamp was below r,
-- then after the refresh every cell holds the value a from-scratch
-- evaluation gives, the same consistency holds again, and every stamp is
-- below r + 1, so the argument repeats at every later revision. It refreshes
-- every query at every revision in order; demand-driven refresh, queries
-- left unverified across revisions, dynamic dependency sets, cycles,
-- failures, and the budgets are not part of this section. This is a
-- specification proof about the model, not a refinement proof of
-- `incremental.ml`.

module Refresh where
  data Fin : ℕ → Set where
    fzero : ∀ {n} → Fin (suc n)
    fsuc : ∀ {n} → Fin n → Fin (suc n)

  infixl 5 _▷_

  -- Vectors grow at the end, so a node's dependencies index the prefix.
  data Vec (A : Set) : ℕ → Set where
    [] : Vec A zero
    _▷_ : ∀ {n} → Vec A n → A → Vec A (suc n)

  lookup : ∀ {A n} → Vec A n → Fin n → A
  lookup (xs ▷ x) fzero = x
  lookup (xs ▷ x) (fsuc i) = lookup xs i

  data Node (n : ℕ) : Set where
    input : ℕ → Node n
    derived : List (Fin n) → (List ℕ → ℕ) → Node n

  data Graph : ℕ → Set where
    [] : Graph zero
    _▷_ : ∀ {n} → Graph n → Node n → Graph (suc n)

  -- From-scratch evaluation with the inputs ι.
  fresh : ∀ {n} → (ℕ → ℕ) → Graph n → Vec ℕ n
  fresh ι [] = []
  fresh ι (g ▷ input k) = fresh ι g ▷ ι k
  fresh ι (g ▷ derived ds f) = fresh ι g ▷ f (map (lookup (fresh ι g)) ds)

  values : ∀ {n} → Vec Cell n → Vec ℕ n
  values [] = []
  values (cs ▷ c) = values cs ▷ value c

  reads : ∀ {n} → Vec Cell n → List (Fin n) → List ℕ
  reads cells ds = map (λ d → value (lookup cells d)) ds

  edges : ∀ {n} → Vec Cell n → Vec Cell n → List (Fin n) → List Edge
  edges old new ds = map (λ d → edge (lookup old d) (lookup new d)) ds

  choose : Bool → Cell → Cell → Cell
  choose true kept recomputed = kept
  choose false kept recomputed = recomputed

  -- One node, after its dependencies were refreshed from `old` to `new`.
  step-node : ∀ {n} (r : ℕ) (ι : ℕ → ℕ) → Node n → Vec Cell n → Vec Cell n → Cell → Cell
  step-node r ι (input k) old new c = publish r c (ι k)
  step-node r ι (derived ds f) old new c =
    choose (all-unchanged (edges old new ds)) c (publish r c (f (reads new ds)))

  refresh : ∀ {n} (r : ℕ) (ι : ℕ → ℕ) → Graph n → Vec Cell n → Vec Cell n
  refresh r ι [] [] = []
  refresh r ι (g ▷ node) (old ▷ c) =
    refresh r ι g old ▷ step-node r ι node old (refresh r ι g old) c

  -- Every derived cell holds its function of its dependencies' cells.
  data Consistent : ∀ {n} → Graph n → Vec Cell n → Set where
    [] : Consistent [] []
    input : ∀ {n} {g : Graph n} {cells c k} →
      Consistent g cells → Consistent (g ▷ input k) (cells ▷ c)
    derived : ∀ {n} {g : Graph n} {cells c ds f} →
      Consistent g cells → value c ≡ f (reads cells ds) →
      Consistent (g ▷ derived ds f) (cells ▷ c)

  data Below (r : ℕ) : ∀ {n} → Vec Cell n → Set where
    [] : Below r []
    _▷_ : ∀ {n} {cells : Vec Cell n} {c} → Below r cells → changed c < r → Below r (cells ▷ c)

  -- Each cell reached its new state through publishes after it was read.
  data Moved : ∀ {n} → Vec Cell n → Vec Cell n → Set where
    [] : Moved [] []
    _▷_ : ∀ {n} {old new : Vec Cell n} {c d} → Moved old new → History c d →
      Moved (old ▷ c) (new ▷ d)

  moved-at : ∀ {n} {old new : Vec Cell n} → Moved old new → ∀ d → History (lookup old d) (lookup new d)
  moved-at (moved ▷ h) fzero = h
  moved-at (moved ▷ h) (fsuc d) = moved-at moved d

  edges-faithful : ∀ {n} {old new : Vec Cell n} → Moved old new → ∀ ds → All Faithful (edges old new ds)
  edges-faithful moved [] = ∅
  edges-faithful {old = old} {new} moved (d ∷ ds) =
    history-faithful (lookup old d) (lookup new d) (moved-at moved d) ▸ edges-faithful moved ds

  now-reads : ∀ {n} (old new : Vec Cell n) ds →
    map (λ e → value (now e)) (edges old new ds) ≡ reads new ds
  now-reads old new [] = refl
  now-reads old new (d ∷ ds) = cong (value (lookup new d) ∷_) (now-reads old new ds)

  seen-reads : ∀ {n} (old new : Vec Cell n) ds →
    map (λ e → value (seen e)) (edges old new ds) ≡ reads old ds
  seen-reads old new [] = refl
  seen-reads old new (d ∷ ds) = cong (value (lookup old d) ∷_) (seen-reads old new ds)

  lookup-values : ∀ {n} (cells : Vec Cell n) d → lookup (values cells) d ≡ value (lookup cells d)
  lookup-values (cells ▷ c) fzero = refl
  lookup-values (cells ▷ c) (fsuc d) = lookup-values cells d

  reads-values : ∀ {n} (cells : Vec Cell n) ds → reads cells ds ≡ map (lookup (values cells)) ds
  reads-values cells [] = refl
  reads-values cells (d ∷ ds) = cong₂ _∷_ (sym (lookup-values cells d)) (reads-values cells ds)

  publish-below : ∀ r c n → changed c < r → changed (publish r c n) < suc r
  publish-below r c n older with n == value c
  ... | true = ≤-step older
  ... | false = ≤-refl′ r
    where
    ≤-refl′ : ∀ r → r < suc r
    ≤-refl′ zero = s≤s z≤n
    ≤-refl′ (suc r) = s≤s (≤-refl′ r)

  -- What the refresh establishes, for a prefix of the graph.
  record Refreshed {n} (r : ℕ) (ι : ℕ → ℕ) (g : Graph n) (old new : Vec Cell n) : Set where
    constructor refreshed
    field
      exact : values new ≡ fresh ι g
      consistent : Consistent g new
      stamped : Below (suc r) new
      moved : Moved old new

  -- A derived node keeps or recomputes its cell correctly.
  record Stepped (r : ℕ) (c d : Cell) (result : ℕ) : Set where
    constructor stepped
    field
      right-value : value d ≡ result
      history : History c d
      stamp : changed d < suc r

  derived-step : ∀ {n} r (old new : Vec Cell n) c ds (f : List ℕ → ℕ) →
    Moved old new → value c ≡ f (reads old ds) → changed c < r →
    Stepped r c (choose (all-unchanged (edges old new ds)) c (publish r c (f (reads new ds))))
      (f (reads new ds))
  derived-step r old new c ds f moved cached older with all-unchanged (edges old new ds) in same
  ... | true =
    stepped
      (trans cached (cong f (trans (sym (seen-reads old new ds))
        (trans (sym (unchanged-values (edges old new ds) (edges-faithful moved ds) same))
          (now-reads old new ds)))))
      done (≤-step older)
  ... | false =
    stepped (publish-value r c (f (reads new ds))) (rerun r (f (reads new ds)) older done)
      (publish-below r c (f (reads new ds)) older)

  refresh-correct : ∀ {n} r ι (g : Graph n) old → Consistent g old → Below r old →
    Refreshed r ι g old (refresh r ι g old)
  refresh-correct r ι [] [] [] [] = refreshed refl [] [] []
  refresh-correct r ι (g ▷ input k) (old ▷ c) (input cons) (below ▷ older)
    with refresh-correct r ι g old cons below
  ... | refreshed exact consistent stamped moved =
    refreshed (cong₂ _▷_ exact (publish-value r c (ι k))) (input consistent)
      (stamped ▷ publish-below r c (ι k) older) (moved ▷ rerun r (ι k) older done)
  refresh-correct r ι (g ▷ derived ds f) (old ▷ c) (derived cons cached) (below ▷ older)
    with refresh-correct r ι g old cons below
  ... | refreshed exact consistent stamped moved
    with derived-step r old (refresh r ι g old) c ds f moved cached older
  ...   | stepped right-value history stamp =
    refreshed
      (cong₂ _▷_ exact
        (trans right-value (cong f (trans (reads-values (refresh r ι g old) ds)
          (cong (λ vs → map (lookup vs) ds) exact)))))
      (derived consistent right-value) (stamped ▷ stamp) (moved ▷ history)

  -- So a refresh gives every query its from-scratch value, and the state it
  -- leaves satisfies the hypotheses of the next refresh.
  refresh-exact : ∀ {n} r ι (g : Graph n) old → Consistent g old → Below r old →
    values (refresh r ι g old) ≡ fresh ι g
  refresh-exact r ι g old cons below = Refreshed.exact (refresh-correct r ι g old cons below)
