{-# OPTIONS --safe --without-K #-}

-- Lazy computed nodes, after alien-signals' pull phase.
--
-- A sweep recomputes only the observed (live) computed nodes; every
-- other computed node whose inputs may have changed is marked stale and
-- keeps its old value. A read refreshes the stale nodes in topological
-- order. Live nodes are closed under dependencies, as an effect's
-- subscription reaches everything the effect reads.
--
-- Proved here: after a lazy sweep every clean node agrees with
-- evaluation from scratch and its change bit is exact, and every live node
-- is clean (`lazy-sweep`); the invariant holds again for the next sweep;
-- only live nodes recompute (`only-live`); and a read after any sweep
-- returns the value of evaluation from scratch (`read-fresh`).
module signals.lazy where

open import prelude.bool using (Bool; true; false; _∨_; ∨-false-left; ∨-false-right)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt; _×_; _,_; ¬_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ; zero; suc)
open import signals.graph using
  ( none; Ctx; _∋_; here; there; Env; lookup; Deps; []; _∷_; select; Graph; ∅
  ; signal; computed; Sources; eval; derive; Patch; apply; Mask; bit; anyDep
  ; Flag; same; moved; differs; flag-differs; length; positions
  )

------------------------------------------------------------------------
-- The lazy sweep

record Lazy (Γ : Ctx) : Set where
  constructor lazy
  field
    values : Env Γ
    changed : Mask Γ
    stale : Mask Γ
    log : List ℕ

open Lazy public using (values; changed; stale; log)

live-node : ∀ {Γ Δ A} → Bool → DecEq A → Deps Γ Δ → (Env Δ → A) → A →
  Lazy Γ → Lazy (A ∷ Γ)
live-node false e ds f v (lazy vs ch st l) = lazy (v , vs) (false , ch) (false , st) l
live-node {Γ} true e ds f v (lazy vs ch st l) = settle (f (select ds vs))
  where
  settle : _ → Lazy _
  settle w = lazy (w , vs) (differs (e v w) , ch) (false , st) (length Γ ∷ l)

idle-node : ∀ {Γ A} → Bool → Bool → A → Lazy Γ → Lazy (A ∷ Γ)
idle-node true _ v (lazy vs ch st l) = lazy (v , vs) (false , ch) (true , st) l
idle-node false s v (lazy vs ch st l) = lazy (v , vs) (false , ch) (s , st) l

keep-signal : ∀ {Γ A} → A → Lazy Γ → Lazy (A ∷ Γ)
keep-signal v (lazy vs ch st l) = lazy (v , vs) (false , ch) (false , st) l

put-signal : ∀ {Γ A} → DecEq A → A → A → Lazy Γ → Lazy (A ∷ Γ)
put-signal e v w (lazy vs ch st l) = lazy (w , vs) (differs (e v w) , ch) (false , st) l

visit-live : ∀ {Γ Δ A} → DecEq A → Deps Γ Δ → (Env Δ → A) → A → Lazy Γ →
  Lazy (A ∷ Γ)
visit-live e ds f v r = live-node (anyDep (changed r) ds) e ds f v r

visit-idle : ∀ {Γ Δ A} → Deps Γ Δ → Bool → A → Lazy Γ → Lazy (A ∷ Γ)
visit-idle ds s v r = idle-node (anyDep (changed r) ds ∨ anyDep (stale r) ds) s v r

-- `live` marks the observed nodes; `st` the nodes stale before the sweep.
sweep : ∀ {Γ} (G : Graph Γ) → Mask Γ → Patch G → Env Γ → Mask Γ → Lazy Γ
sweep ∅ _ _ _ _ = lazy tt tt tt []
sweep (signal G e) (_ , live) (nothing , p) (v , vs) (_ , st) =
  keep-signal v (sweep G live p vs st)
sweep (signal G e) (_ , live) (just w , p) (v , vs) (_ , st) =
  put-signal e v w (sweep G live p vs st)
sweep (computed G e ds f) (true , live) p (v , vs) (_ , st) =
  visit-live e ds f v (sweep G live p vs st)
sweep (computed G e ds f) (false , live) p (v , vs) (s , st) =
  visit-idle ds s v (sweep G live p vs st)

-- A read refreshes every stale computed node, oldest first.
refresh : ∀ {Γ} (G : Graph Γ) → Env Γ → Mask Γ → Env Γ
refresh ∅ _ _ = tt
refresh (signal G _) (v , vs) (_ , st) = v , refresh G vs st
refresh (computed G _ ds f) (v , vs) (s , st) = pick ds f v s (refresh G vs st)
  where
  pick : ∀ {Γ Δ A} → Deps Γ Δ → (Env Δ → A) → A → Bool → Env Γ → Env (A ∷ Γ)
  pick ds f v true r = f (select ds r) , r
  pick ds f v false r = v , r

read : ∀ {Γ A} (G : Graph Γ) → Env Γ → Mask Γ → Γ ∋ A → A
read G vs st x = lookup (refresh G vs st) x

------------------------------------------------------------------------
-- Invariants

-- What a sweep knows about one node: it is stale, or it holds the new
-- value and its change bit is exact.
data Cell {A : Set} : Bool → A → A → Bool → A → Set where
  stale-cell : ∀ {c o n v} → Cell c o n true v
  fresh-cell : ∀ {c o n} → Flag c o n → Cell c o n false n

Fresh : ∀ {Γ} → Mask Γ → Env Γ → Env Γ → Mask Γ → Env Γ → Set
Fresh {[]} _ _ _ _ _ = ⊤
Fresh {A ∷ Γ} (c , cs) (o , os) (n , ns) (s , ss) (v , vs) =
  Cell c o n s v × Fresh cs os ns ss vs

-- Before a sweep: signals and clean computed nodes hold their values, and
-- live nodes are clean.
Before : ∀ {Γ} (G : Graph Γ) → Mask Γ → Mask Γ → Env Γ → Env Γ → Set
Before ∅ _ _ _ _ = ⊤
Before (signal G _) (_ , ls) (s , ss) (v , vs) (x , xs) =
  (s ≡ false) × (v ≡ x) × Before G ls ss vs xs
Before (computed G _ _ _) (l , ls) (s , ss) (v , vs) (x , xs) =
  (s ≡ false → v ≡ x) × (l ≡ true → s ≡ false) × Before G ls ss vs xs

-- Every live computed node reads only live nodes.
DepsLive : ∀ {Γ Δ} → Mask Γ → Deps Γ Δ → Set
DepsLive m [] = ⊤
DepsLive m (x ∷ ds) = (bit m x ≡ true) × DepsLive m ds

Closed : ∀ {Γ} (G : Graph Γ) → Mask Γ → Set
Closed ∅ _ = ⊤
Closed (signal G _) (_ , m) = Closed G m
Closed (computed G _ ds _) (true , m) = DepsLive m ds × Closed G m
Closed (computed G _ ds _) (false , m) = Closed G m

------------------------------------------------------------------------
-- Node lemmas

cell-quiet : ∀ {A : Set} {o n v : A} → Cell false o n false v → (n ≡ o) × (v ≡ n)
cell-quiet (fresh-cell same) = refl , refl

cell-clean : ∀ {A : Set} {c} {o n v : A} → Cell c o n false v → v ≡ n
cell-clean (fresh-cell _) = refl

fresh-quiet : ∀ {Γ A} {ch st : Mask Γ} {o n v : Env Γ} (x : Γ ∋ A) →
  Fresh ch o n st v → bit ch x ≡ false → bit st x ≡ false →
  (lookup n x ≡ lookup o x) × (lookup v x ≡ lookup n x)
fresh-quiet {ch = _ , _} {_ , _} {_ , _} {_ , _} {_ , _} here (c , _) refl refl = cell-quiet c
fresh-quiet {ch = _ , _} {_ , _} {_ , _} {_ , _} {_ , _} (there x) (_ , f) a b =
  fresh-quiet x f a b

fresh-clean : ∀ {Γ A} {ch st : Mask Γ} {o n v : Env Γ} (x : Γ ∋ A) →
  Fresh ch o n st v → bit st x ≡ false → lookup v x ≡ lookup n x
fresh-clean {ch = _ , _} {_ , _} {_ , _} {_ , _} {_ , _} here (c , _) refl = cell-clean c
fresh-clean {ch = _ , _} {_ , _} {_ , _} {_ , _} {_ , _} (there x) (_ , f) b =
  fresh-clean x f b

-- Inputs that neither changed nor went stale are the same as before.
quiet-inputs : ∀ {Γ Δ} {ch st : Mask Γ} {o n v : Env Γ} (ds : Deps Γ Δ) →
  Fresh ch o n st v → (anyDep ch ds ∨ anyDep st ds) ≡ false →
  (select ds n ≡ select ds o) × (select ds v ≡ select ds n)
quiet-inputs [] _ _ = refl , refl
quiet-inputs {ch = ch} {st} (x ∷ ds) f q with
  fresh-quiet x f
    (∨-false-left (bit ch x) (∨-false-left (bit ch x ∨ anyDep ch ds) q))
    (∨-false-left (bit st x) (∨-false-right (bit ch x ∨ anyDep ch ds) q))
  | quiet-inputs ds f
      (or-false (∨-false-right (bit ch x) (∨-false-left (bit ch x ∨ anyDep ch ds) q))
        (∨-false-right (bit st x) (∨-false-right (bit ch x ∨ anyDep ch ds) q)))
  where
  or-false : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
  or-false refl refl = refl
... | n≡o , v≡n | ns≡os , vs≡ns = cong₂ _,_ n≡o ns≡os , cong₂ _,_ v≡n vs≡ns

-- Inputs that are clean hold their new values.
clean-inputs : ∀ {Γ Δ} {ch st : Mask Γ} {o n v : Env Γ} (ds : Deps Γ Δ) →
  Fresh ch o n st v → anyDep st ds ≡ false → select ds v ≡ select ds n
clean-inputs [] _ _ = refl
clean-inputs {st = st} (x ∷ ds) f q =
  cong₂ _,_ (fresh-clean x f (∨-false-left (bit st x) q))
    (clean-inputs ds f (∨-false-right (bit st x) q))

LiveClean : ∀ {Γ} → Mask Γ → Mask Γ → Set
LiveClean {[]} _ _ = ⊤
LiveClean {_ ∷ Γ} (l , ls) (s , ss) = (l ≡ true → s ≡ false) × LiveClean ls ss

live-bit : ∀ {Γ A} {live st : Mask Γ} (x : Γ ∋ A) → LiveClean live st →
  bit live x ≡ true → bit st x ≡ false
live-bit {live = _ , _} {_ , _} here (c , _) l = c l
live-bit {live = _ , _} {_ , _} (there x) (_ , c) l = live-bit x c l

live-inputs : ∀ {Γ Δ} {live st : Mask Γ} (ds : Deps Γ Δ) → LiveClean live st →
  DepsLive live ds → anyDep st ds ≡ false
live-inputs [] _ _ = refl
live-inputs {st = st} (x ∷ ds) c (l , ls) =
  trans (cong (_∨ anyDep st ds) (live-bit x c l)) (live-inputs ds c ls)

------------------------------------------------------------------------
-- The sweep keeps the invariant

record After {Γ} (G : Graph Γ) (live : Mask Γ) (o n : Env Γ) (r : Lazy Γ) : Set where
  constructor after
  field
    fresh : Fresh (changed r) o n (stale r) (values r)
    live-clean : LiveClean live (stale r)
    before : Before G live (stale r) (values r) n

or-false : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
or-false {false} refl refl = refl

kept-cell : ∀ {A : Set} {o n : A} → n ≡ o → Cell false o n false o
kept-cell refl = fresh-cell same

moved-cell : ∀ {A : Set} {c} {o n w : A} → w ≡ n → Flag c o w → Cell c o n false w
moved-cell refl f = fresh-cell f

live-lemma : ∀ {Γ Δ A} {G : Graph Γ} (e : DecEq A) (ds : Deps Γ Δ) (g : Env Δ → A)
  {live : Mask Γ} {O N : Env Γ} (v : A) → v ≡ g (select ds O) → (r : Lazy Γ) →
  After G live O N r → DepsLive live ds →
  After (computed G e ds g) (true , live) (derive ds g O) (derive ds g N)
    (visit-live e ds g v r)
live-lemma e ds g {O = O} {N} v refl (lazy vs ch st l) (after f c b) dl =
  decide (anyDep ch ds) refl
  where
  clean = live-inputs ds c dl
  decide : ∀ β → anyDep ch ds ≡ β →
    After _ _ (derive ds g O) (derive ds g N) (live-node β e ds g v (lazy vs ch st l))
  decide false q with quiet-inputs ds f (or-false q clean)
  ... | n≡o , _ =
    after (kept-cell (cong g n≡o) , f) ((λ _ → refl) , c)
      ((λ _ → sym (cong g n≡o)) , (λ _ → refl) , b)
  decide true q =
    after (moved-cell (cong g (clean-inputs ds f clean)) (flag-differs (e v _)) , f)
      ((λ _ → refl) , c)
      ((λ _ → cong g (clean-inputs ds f clean)) , (λ _ → refl) , b)

idle-lemma : ∀ {Γ Δ A} {G : Graph Γ} (e : DecEq A) (ds : Deps Γ Δ) (g : Env Δ → A)
  {live : Mask Γ} {O N : Env Γ} (σ : Bool) (v : A) → (σ ≡ false → v ≡ g (select ds O)) →
  (r : Lazy Γ) → After G live O N r →
  After (computed G e ds g) (false , live) (derive ds g O) (derive ds g N)
    (visit-idle ds σ v r)
idle-lemma e ds g {O = O} {N} σ v clean (lazy vs ch st l) (after f c b) =
  decide (anyDep ch ds ∨ anyDep st ds) refl
  where
  decide : ∀ β → (anyDep ch ds ∨ anyDep st ds) ≡ β →
    After (computed _ e ds g) (false , _) (derive ds g O) (derive ds g N)
      (idle-node β σ v (lazy vs ch st l))
  decide true _ = after (stale-cell , f) ((λ ()) , c) ((λ ()) , (λ ()) , b)
  decide false q = settled σ clean
    where
    settled : ∀ σ → (σ ≡ false → v ≡ g (select ds O)) →
      After (computed _ e ds g) (false , _) (derive ds g O) (derive ds g N)
        (idle-node false σ v (lazy vs ch st l))
    settled true _ = after (stale-cell , f) ((λ ()) , c) ((λ ()) , (λ ()) , b)
    settled false v≡ with v≡ refl | quiet-inputs ds f q
    ... | refl | n≡o , _ =
      after (kept-cell (cong g n≡o) , f) ((λ ()) , c)
        ((λ _ → sym (cong g n≡o)) , (λ ()) , b)

lazy-sweep : ∀ {Γ} (G : Graph Γ) (live : Mask Γ) (s : Sources G) (p : Patch G)
  (vs : Env Γ) (st : Mask Γ) → Closed G live → Before G live st vs (eval G s) →
  After G live (eval G s) (eval G (apply G p s)) (sweep G live p vs st)
lazy-sweep ∅ _ _ _ _ _ _ _ = after tt tt tt
lazy-sweep (signal G e) (_ , live) (x , s) (nothing , p) (v , vs) (_ , st) cl (refl , refl , b) =
  keep (sweep G live p vs st) (lazy-sweep G live s p vs st cl b)
  where
  keep : ∀ r → After G live (eval G s) (eval G (apply G p s)) r →
    After (signal G e) (_ , live) (x , eval G s) (x , eval G (apply G p s)) (keep-signal x r)
  keep (lazy _ _ _ _) (after f c b′) =
    after (fresh-cell same , f) ((λ _ → refl) , c) (refl , refl , b′)
lazy-sweep (signal G e) (_ , live) (x , s) (just w , p) (v , vs) (_ , st) cl (refl , refl , b) =
  put (sweep G live p vs st) (lazy-sweep G live s p vs st cl b)
  where
  put : ∀ r → After G live (eval G s) (eval G (apply G p s)) r →
    After (signal G e) (_ , live) (x , eval G s) (w , eval G (apply G p s)) (put-signal e x w r)
  put (lazy _ _ _ _) (after f c b′) =
    after (fresh-cell (flag-differs (e x w)) , f) ((λ _ → refl) , c) (refl , refl , b′)
lazy-sweep (computed G e ds g) (true , live) s p (v , vs) (σ , st) (dl , cl) (clean , lc , b) =
  live-lemma e ds g v (clean (lc refl)) (sweep G live p vs st)
    (lazy-sweep G live s p vs st cl b) dl
lazy-sweep (computed G e ds g) (false , live) s p (v , vs) (σ , st) cl (clean , lc , b) =
  idle-lemma e ds g σ v clean (sweep G live p vs st) (lazy-sweep G live s p vs st cl b)

------------------------------------------------------------------------
-- Starting, reading and laziness

-- A store evaluated from scratch, with nothing stale, satisfies the
-- invariant.
start-before : ∀ {Γ} (G : Graph Γ) (live : Mask Γ) (s : Sources G) →
  Before G live none (eval G s) (eval G s)
start-before ∅ _ _ = tt
start-before (signal G _) (_ , live) (_ , s) = refl , refl , start-before G live s
start-before (computed G _ _ _) (_ , live) s =
  (λ _ → refl) , (λ _ → refl) , start-before G live s

refreshed : ∀ {Γ} (G : Graph Γ) (live : Mask Γ) (s : Sources G) (vs : Env Γ)
  (st : Mask Γ) → Before G live st vs (eval G s) → refresh G vs st ≡ eval G s
refreshed ∅ _ _ _ _ _ = refl
refreshed (signal G _) (_ , live) (x , s) (v , vs) (_ , st) (_ , v≡ , b) =
  cong₂ _,_ v≡ (refreshed G live s vs st b)
refreshed (computed G _ ds g) (_ , live) s (v , vs) (true , st) (_ , _ , b) =
  cong (λ r → g (select ds r) , r) (refreshed G live s vs st b)
refreshed (computed G _ ds g) (_ , live) s (v , vs) (false , st) (clean , _ , b) =
  cong₂ _,_ (clean refl) (refreshed G live s vs st b)

-- A read after any lazy sweep returns the value of evaluation from scratch.
read-fresh : ∀ {Γ A} (G : Graph Γ) (live : Mask Γ) (s : Sources G) (p : Patch G)
  (vs : Env Γ) (st : Mask Γ) → Closed G live → Before G live st vs (eval G s) →
  (x : Γ ∋ A) →
  read G (values (sweep G live p vs st)) (stale (sweep G live p vs st)) x ≡
    lookup (eval G (apply G p s)) x
read-fresh G live s p vs st cl b x =
  cong (λ r → lookup r x)
    (refreshed G live (apply G p s) (values (sweep G live p vs st))
      (stale (sweep G live p vs st))
      (After.before (lazy-sweep G live s p vs st cl b)))

data Sublist : List ℕ → List ℕ → Set where
  [] : Sublist [] []
  skip : ∀ {xs ys y} → Sublist xs ys → Sublist xs (y ∷ ys)
  keep : ∀ {xs ys x} → Sublist xs ys → Sublist (x ∷ xs) (x ∷ ys)

skip-bit : ∀ {Γ A} (b : Bool) {m : Mask Γ} {l} → Sublist l (positions m) →
  Sublist l (positions {A ∷ Γ} (b , m))
skip-bit true s = skip s
skip-bit false s = s

-- Only live nodes recompute: the log lists live positions only.
only-live : ∀ {Γ} (G : Graph Γ) (live : Mask Γ) (p : Patch G) (vs : Env Γ)
  (st : Mask Γ) → Sublist (log (sweep G live p vs st)) (positions live)
only-live ∅ _ _ _ _ = []
only-live (signal G e) (b , live) (nothing , p) (v , vs) (_ , st) =
  keep-log b (sweep G live p vs st) (only-live G live p vs st)
  where
  keep-log : ∀ b r → Sublist (log r) (positions live) →
    Sublist (log (keep-signal v r)) (positions (b , live))
  keep-log b (lazy _ _ _ _) s = skip-bit b s
only-live (signal G e) (b , live) (just w , p) (v , vs) (_ , st) =
  put-log b (sweep G live p vs st) (only-live G live p vs st)
  where
  put-log : ∀ b r → Sublist (log r) (positions live) →
    Sublist (log (put-signal e v w r)) (positions (b , live))
  put-log b (lazy _ _ _ _) s = skip-bit b s
only-live {A ∷ Γ} (computed G e ds g) (true , live) p (v , vs) (_ , st) =
  live-log (sweep G live p vs st) (only-live G live p vs st)
  where
  live-log : ∀ r → Sublist (log r) (positions live) →
    Sublist (log (visit-live e ds g v r)) (positions {A ∷ Γ} (true , live))
  live-log (lazy vs′ ch st′ l) s = decide (anyDep ch ds)
    where
    decide : ∀ β → Sublist (log (live-node β e ds g v (lazy vs′ ch st′ l)))
      (positions {A ∷ Γ} (true , live))
    decide false = skip s
    decide true = keep s
only-live {A ∷ Γ} (computed G e ds g) (false , live) p (v , vs) (σ , st) =
  idle-log (sweep G live p vs st) (only-live G live p vs st)
  where
  idle-log : ∀ r → Sublist (log r) (positions live) →
    Sublist (log (visit-idle ds σ v r)) (positions {A ∷ Γ} (false , live))
  idle-log (lazy vs′ ch st′ l) s = decide (anyDep ch ds ∨ anyDep st′ ds)
    where
    decide : ∀ β → Sublist (log (idle-node β σ v (lazy vs′ ch st′ l)))
      (positions {A ∷ Γ} (false , live))
    decide true = s
    decide false = s
