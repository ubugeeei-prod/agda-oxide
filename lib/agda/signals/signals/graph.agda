{-# OPTIONS --safe --without-K #-}

-- A push-pull signal graph after alien-signals, as an executable model.
--
-- A graph lists its nodes oldest first: a source signal holds a written
-- value and a computed node derives its value from earlier nodes. Because a
-- computed node can only name nodes declared before it, every graph is
-- acyclic and its declaration order is a topological order.
--
-- An update writes a batch of source values and then propagates the batch in
-- one sweep. The sweep marks a node changed when its value differs from the
-- cached one, and recomputes a computed node only when one of its
-- dependencies changed. A recomputed value equal to the cached one stops the
-- propagation there, as alien-signals' equality check does.
module signals.graph where

open import prelude.bool using
  (Bool; true; false; _∨_; true≢false; ∨-false-left; ∨-false-right)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt; _×_; _,_; ¬_; ⊥-elim)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ; zero; suc; _≤_; _<_; ≤-step; ≤-refl; ≤-trans)

------------------------------------------------------------------------
-- Contexts, environments and dependencies

-- The types of the nodes declared so far, newest first.
Ctx : Set₁
Ctx = List Set

infix 4 _∋_

-- A reference to an earlier node of the given type.
data _∋_ : Ctx → Set → Set₁ where
  here : ∀ {Γ A} → (A ∷ Γ) ∋ A
  there : ∀ {Γ A B} → Γ ∋ A → (B ∷ Γ) ∋ A

-- One value for every node.
Env : Ctx → Set
Env [] = ⊤
Env (A ∷ Γ) = A × Env Γ

lookup : ∀ {Γ A} → Env Γ → Γ ∋ A → A
lookup (v , _) here = v
lookup (_ , vs) (there x) = lookup vs x

-- The dependencies a computed node reads, with their types.
data Deps (Γ : Ctx) : Ctx → Set₁ where
  [] : Deps Γ []
  _∷_ : ∀ {A Δ} → Γ ∋ A → Deps Γ Δ → Deps Γ (A ∷ Δ)

select : ∀ {Γ Δ} → Deps Γ Δ → Env Γ → Env Δ
select [] _ = tt
select (x ∷ ds) vs = lookup vs x , select ds vs

------------------------------------------------------------------------
-- Graphs and their meaning

data Graph : Ctx → Set₁ where
  ∅ : Graph []
  signal : ∀ {Γ A} → Graph Γ → DecEq A → Graph (A ∷ Γ)
  computed : ∀ {Γ Δ A} → Graph Γ → DecEq A → Deps Γ Δ → (Env Δ → A) →
    Graph (A ∷ Γ)

-- The written values of the source signals.
Sources : ∀ {Γ} → Graph Γ → Set
Sources ∅ = ⊤
Sources (signal {A = A} G _) = A × Sources G
Sources (computed G _ _ _) = Sources G

derive : ∀ {Γ Δ A} → Deps Γ Δ → (Env Δ → A) → Env Γ → Env (A ∷ Γ)
derive ds f vs = f (select ds vs) , vs

-- The value of every node computed from scratch: the specification that
-- the incremental sweep must agree with.
eval : ∀ {Γ} (G : Graph Γ) → Sources G → Env Γ
eval ∅ _ = tt
eval (signal G _) (v , s) = v , eval G s
eval (computed G _ ds f) s = derive ds f (eval G s)

------------------------------------------------------------------------
-- Batched writes

-- At most one pending write per source signal. A batch is a patch.
Patch : ∀ {Γ} → Graph Γ → Set
Patch ∅ = ⊤
Patch (signal {A = A} G _) = Maybe A × Patch G
Patch (computed G _ _ _) = Patch G

unchanged : ∀ {Γ} (G : Graph Γ) → Patch G
unchanged ∅ = tt
unchanged (signal G _) = nothing , unchanged G
unchanged (computed G _ _ _) = unchanged G

apply : ∀ {Γ} (G : Graph Γ) → Patch G → Sources G → Sources G
apply ∅ _ _ = tt
apply (signal G _) (nothing , p) (v , s) = v , apply G p s
apply (signal G _) (just w , p) (_ , s) = w , apply G p s
apply (computed G _ _ _) p s = apply G p s

-- A handle on a source signal of a graph.
data Source : ∀ {Γ} → Graph Γ → Set → Set₁ where
  this : ∀ {Γ A} {G : Graph Γ} {e : DecEq A} → Source (signal G e) A
  past-signal : ∀ {Γ A B} {G : Graph Γ} {e : DecEq B} →
    Source G A → Source (signal G e) A
  past-computed : ∀ {Γ Δ A B} {G : Graph Γ} {e : DecEq B}
    {ds : Deps Γ Δ} {f : Env Δ → B} →
    Source G A → Source (computed G e ds f) A

node : ∀ {Γ A} {G : Graph Γ} → Source G A → Γ ∋ A
node this = here
node (past-signal x) = there (node x)
node (past-computed x) = there (node x)

-- Record a write in a batch. A later write to the same signal replaces an
-- earlier one, so only the last value written in a batch is propagated.
write : ∀ {Γ A} {G : Graph Γ} → Source G A → A → Patch G → Patch G
write this w (_ , p) = just w , p
write (past-signal x) w (m , p) = m , write x w p
write (past-computed x) w p = write x w p

------------------------------------------------------------------------
-- Change masks

Mask : Ctx → Set
Mask [] = ⊤
Mask (_ ∷ Γ) = Bool × Mask Γ

bit : ∀ {Γ A} → Mask Γ → Γ ∋ A → Bool
bit (b , _) here = b
bit (_ , m) (there x) = bit m x

-- Add a node to a mask.
mark : ∀ {Γ A} → Γ ∋ A → Mask Γ → Mask Γ
mark here (_ , m) = true , m
mark (there x) (b , m) = b , mark x m

mark-here : ∀ {Γ A} (x : Γ ∋ A) (m : Mask Γ) → bit (mark x m) x ≡ true
mark-here here (_ , _) = refl
mark-here (there x) (_ , m) = mark-here x m

mark-keeps : ∀ {Γ A B} (x : Γ ∋ A) (y : Γ ∋ B) (m : Mask Γ) → bit m y ≡ true →
  bit (mark x m) y ≡ true
mark-keeps here here (_ , _) _ = refl
mark-keeps here (there y) (_ , _) b = b
mark-keeps (there x) here (_ , _) b = b
mark-keeps (there x) (there y) (_ , m) b = mark-keeps x y m b

anyDep : ∀ {Γ Δ} → Mask Γ → Deps Γ Δ → Bool
anyDep m [] = false
anyDep m (x ∷ ds) = bit m x ∨ anyDep m ds

-- `Flag b x y` holds when `b` says exactly whether `x` became `y`.
data Flag {A : Set} : Bool → A → A → Set where
  same : ∀ {x} → Flag false x x
  moved : ∀ {x y} → ¬ (x ≡ y) → Flag true x y

-- A mask is exact for an update when each bit tells whether that node's
-- value changed.
Changes : ∀ {Γ} → Mask Γ → Env Γ → Env Γ → Set
Changes {[]} _ _ _ = ⊤
Changes {A ∷ Γ} (b , m) (x , xs) (y , ys) = Flag b x y × Changes m xs ys

------------------------------------------------------------------------
-- The propagation sweep

length : Ctx → ℕ
length [] = zero
length (_ ∷ Γ) = suc (length Γ)

-- The position of a node, counted from the oldest node of the graph.
position : ∀ {Γ A} → Γ ∋ A → ℕ
position {_ ∷ Γ} here = length Γ
position (there x) = position x

record Step (Γ : Ctx) : Set where
  constructor step
  field
    values : Env Γ
    changed : Mask Γ
    -- The positions of the recomputed nodes, most recent first.
    log : List ℕ

open Step public using (values; changed; log)

differs : ∀ {A : Set} {x y : A} → Dec (x ≡ y) → Bool
differs (yes _) = false
differs (no _) = true

keep : ∀ {Γ A} → A → Step Γ → Step (A ∷ Γ)
keep v (step vs ch l) = step (v , vs) (false , ch) l

assign : ∀ {Γ A} → DecEq A → A → A → Step Γ → Step (A ∷ Γ)
assign e v w (step vs ch l) = step (w , vs) (differs (e v w) , ch) l

settle : ∀ {Γ A} → DecEq A → A → A → Step Γ → Step (A ∷ Γ)
settle {Γ} e v w (step vs ch l) =
  step (w , vs) (differs (e v w) , ch) (length Γ ∷ l)

-- Pattern matching on the decision keeps a strict backend from computing
-- the new value of a node whose dependencies did not change.
rerun : ∀ {Γ Δ A} → Bool → DecEq A → Deps Γ Δ → (Env Δ → A) → A →
  Step Γ → Step (A ∷ Γ)
rerun false e ds f v r = keep v r
rerun true e ds f v r = settle e v (f (select ds (values r))) r

-- Visit a computed node once the sweep has settled every earlier node.
visit : ∀ {Γ Δ A} → DecEq A → Deps Γ Δ → (Env Δ → A) → A → Step Γ →
  Step (A ∷ Γ)
visit e ds f v r = rerun (anyDep (changed r) ds) e ds f v r

propagate : ∀ {Γ} (G : Graph Γ) → Patch G → Env Γ → Step Γ
propagate ∅ _ _ = step tt tt []
propagate (signal G e) (nothing , p) (v , vs) = keep v (propagate G p vs)
propagate (signal G e) (just w , p) (v , vs) = assign e v w (propagate G p vs)
propagate (computed G e ds f) p (v , vs) = visit e ds f v (propagate G p vs)

------------------------------------------------------------------------
-- Glitch freedom: the sweep agrees with evaluation from scratch

flag-differs : ∀ {A : Set} {x y : A} (d : Dec (x ≡ y)) → Flag (differs d) x y
flag-differs (yes refl) = same
flag-differs (no ne) = moved ne

flag-false : ∀ {A b} {x y : A} → Flag b x y → b ≡ false → y ≡ x
flag-false same _ = refl
flag-false (moved _) ()

flag-true : ∀ {A b} {x y : A} → Flag b x y → b ≡ true → ¬ (x ≡ y)
flag-true same ()
flag-true (moved ne) _ = ne

unchanged-node : ∀ {Γ A} {m : Mask Γ} {old new : Env Γ} (x : Γ ∋ A) →
  Changes m old new → bit m x ≡ false → lookup new x ≡ lookup old x
unchanged-node {m = _ , _} {_ , _} {_ , _} here (f , _) b = flag-false f b
unchanged-node {m = _ , _} {_ , _} {_ , _} (there x) (_ , c) b =
  unchanged-node x c b

changed-node : ∀ {Γ A} {m : Mask Γ} {old new : Env Γ} (x : Γ ∋ A) →
  Changes m old new → bit m x ≡ true → ¬ (lookup old x ≡ lookup new x)
changed-node {m = _ , _} {_ , _} {_ , _} here (f , _) b = flag-true f b
changed-node {m = _ , _} {_ , _} {_ , _} (there x) (_ , c) b =
  changed-node x c b

-- A computed node whose dependencies did not change reads the same inputs.
unchanged-inputs : ∀ {Γ Δ} {m : Mask Γ} {old new : Env Γ} (ds : Deps Γ Δ) →
  Changes m old new → anyDep m ds ≡ false → select ds new ≡ select ds old
unchanged-inputs [] _ _ = refl
unchanged-inputs {m = m} (x ∷ ds) c none =
  cong₂ _,_ (unchanged-node x c (∨-false-left (bit m x) none))
    (unchanged-inputs ds c (∨-false-right (bit m x) none))

-- The sweep's result for an update `p` of the sources `s`.
record Agrees {Γ} (G : Graph Γ) (s : Sources G) (p : Patch G) (r : Step Γ) :
    Set where
  constructor agrees
  field
    -- Every node holds the value evaluation from scratch gives it.
    consistent : values r ≡ eval G (apply G p s)
    -- The change mask is exact.
    exact : Changes (changed r) (eval G s) (values r)

rerun-agrees : ∀ {Γ Δ A} (e : DecEq A) (ds : Deps Γ Δ) (f : Env Δ → A)
  {old new : Env Γ} (b : Bool) (r : Step Γ) → anyDep (changed r) ds ≡ b →
  values r ≡ new → Changes (changed r) old (values r) →
  (values (rerun b e ds f (f (select ds old)) r) ≡ derive ds f new) ×
  Changes (changed (rerun b e ds f (f (select ds old)) r))
    (derive ds f old) (values (rerun b e ds f (f (select ds old)) r))
rerun-agrees e ds f false (step vs ch l) none refl c =
  cong (λ i → f i , vs) (sym (unchanged-inputs ds c none)) , same , c
rerun-agrees e ds f {old} true (step vs ch l) _ refl c =
  refl , flag-differs (e (f (select ds old)) (f (select ds vs))) , c

-- Glitch freedom. After a batch, every node, computed ones included, holds
-- exactly the value it would have if the graph were evaluated afresh on the
-- new source values: no node ever exposes a mix of old and new inputs.
sweep : ∀ {Γ} (G : Graph Γ) (s : Sources G) (p : Patch G) →
  Agrees G s p (propagate G p (eval G s))
sweep ∅ _ _ = agrees refl tt
sweep (signal G e) (v , s) (nothing , p) with sweep G s p
... | agrees ok c = agrees (cong (v ,_) ok) (same , c)
sweep (signal G e) (v , s) (just w , p) with sweep G s p
... | agrees ok c = agrees (cong (w ,_) ok) (flag-differs (e v w) , c)
sweep (computed G e ds f) s p with sweep G s p
... | agrees ok c with rerun-agrees e ds f
      (anyDep (changed (propagate G p (eval G s))) ds)
      (propagate G p (eval G s)) refl ok c
...   | ok′ , c′ = agrees ok′ c′

------------------------------------------------------------------------
-- Topological order: the sweep's log ascends, so no node runs twice

-- `Below n ms`: the list descends strictly and stays below `n`. Read from
-- its end, the log ascends: each node runs once at most, after every node
-- it can depend on.
data Below : ℕ → List ℕ → Set where
  [] : ∀ {n} → Below n []
  _∷_ : ∀ {n m ms} → m < n → Below m ms → Below n (m ∷ ms)

below-weaken : ∀ {n k ms} → n ≤ k → Below n ms → Below k ms
below-weaken _ [] = []
below-weaken n≤k (m<n ∷ b) = ≤-trans m<n n≤k ∷ b

below-suc : ∀ {n ms} → Below n ms → Below (suc n) ms
below-suc = below-weaken (≤-step ≤-refl)

-- Every dependency of a node sits at an earlier position.
position-below : ∀ {Γ A} (x : Γ ∋ A) → position x < length Γ
position-below here = ≤-refl
position-below (there x) = ≤-step (position-below x)

rerun-below : ∀ {Γ Δ A} (b : Bool) (e : DecEq A) (ds : Deps Γ Δ)
  (f : Env Δ → A) (v : A) (r : Step Γ) → Below (length Γ) (log r) →
  Below (suc (length Γ)) (log (rerun b e ds f v r))
rerun-below false e ds f v (step _ _ _) b = below-suc b
rerun-below true e ds f v (step _ _ _) b = ≤-refl ∷ b

ordered : ∀ {Γ} (G : Graph Γ) (p : Patch G) (vs : Env Γ) →
  Below (length Γ) (log (propagate G p vs))
ordered ∅ _ _ = []
ordered (signal G e) (nothing , p) (_ , vs) = below-suc (ordered G p vs)
ordered (signal G e) (just _ , p) (_ , vs) = below-suc (ordered G p vs)
ordered (computed G e ds f) p (v , vs) =
  rerun-below (anyDep (changed (propagate G p vs)) ds) e ds f v
    (propagate G p vs) (ordered G p vs)

------------------------------------------------------------------------
-- Efficiency: a node recomputes exactly when a dependency changed

-- The computed nodes that have a changed dependency under a change mask.
demand : ∀ {Γ} → Graph Γ → Mask Γ → Mask Γ
demand ∅ _ = tt
demand (signal G _) (_ , m) = false , demand G m
demand (computed G _ ds _) (_ , m) = anyDep m ds , demand G m

positions : ∀ {Γ} → Mask Γ → List ℕ
positions {[]} _ = []
positions {_ ∷ Γ} (true , m) = length Γ ∷ positions m
positions {_ ∷ Γ} (false , m) = positions m

rerun-log : ∀ {Γ Δ A} (G : Graph Γ) (b : Bool) (e : DecEq A)
  (ds : Deps Γ Δ) (f : Env Δ → A) (v : A) (r : Step Γ) →
  anyDep (changed r) ds ≡ b → log r ≡ positions (demand G (changed r)) →
  log (rerun b e ds f v r) ≡
    positions {A ∷ Γ}
      (demand (computed G e ds f) (changed (rerun b e ds f v r)))
rerun-log {Γ} {A = A} G false e ds f v (step vs ch l) d ok =
  trans ok (cong (λ b → positions {A ∷ Γ} (b , demand G ch)) (sym d))
rerun-log {Γ} {A = A} G true e ds f v (step vs ch l) d ok =
  trans (cong (length Γ ∷_) ok)
    (cong (λ b → positions {A ∷ Γ} (b , demand G ch)) (sym d))

-- The sweep recomputes the computed nodes with a changed dependency and no
-- others: its log lists exactly the positions `demand` selects.
log-demand : ∀ {Γ} (G : Graph Γ) (p : Patch G) (vs : Env Γ) →
  log (propagate G p vs) ≡
    positions {Γ} (demand G (changed (propagate G p vs)))
log-demand ∅ _ _ = refl
log-demand (signal G e) (nothing , p) (_ , vs) = log-demand G p vs
log-demand (signal G e) (just _ , p) (_ , vs) = log-demand G p vs
log-demand (computed G e ds f) p (v , vs) =
  rerun-log G (anyDep (changed (propagate G p vs)) ds) e ds f v
    (propagate G p vs) refl (log-demand G p vs)

-- Some dependency's value changed between two environments.
data Moved {Γ} (old new : Env Γ) : ∀ {Δ} → Deps Γ Δ → Set₁ where
  first : ∀ {A Δ} {x : Γ ∋ A} {ds : Deps Γ Δ} →
    ¬ (lookup old x ≡ lookup new x) → Moved old new (x ∷ ds)
  later : ∀ {A Δ} {x : Γ ∋ A} {ds : Deps Γ Δ} →
    Moved old new ds → Moved old new (x ∷ ds)

-- A demanded node has a dependency whose value really changed ...
demanded-moved : ∀ {Γ Δ} {m : Mask Γ} {old new : Env Γ} (ds : Deps Γ Δ) →
  Changes m old new → anyDep m ds ≡ true → Moved old new ds
demanded-moved [] _ ()
demanded-moved {m = m} (x ∷ ds) c d = decide-dep (bit m x) refl d
  where
  decide-dep : (a : Bool) → bit m x ≡ a → (a ∨ anyDep m ds) ≡ true →
    Moved _ _ (x ∷ ds)
  decide-dep true b _ = first (changed-node x c b)
  decide-dep false b rest = later (demanded-moved ds c rest)

-- ... and an undemanded node reads exactly its previous inputs.
undemanded-same : ∀ {Γ Δ} {m : Mask Γ} {old new : Env Γ} (ds : Deps Γ Δ) →
  Changes m old new → anyDep m ds ≡ false → select ds new ≡ select ds old
undemanded-same = unchanged-inputs

------------------------------------------------------------------------
-- Quiet updates

none : ∀ {Γ} → Mask Γ
none {[]} = tt
none {_ ∷ Γ} = false , none

anyDep-none : ∀ {Γ Δ} (ds : Deps Γ Δ) → anyDep none ds ≡ false
anyDep-none [] = refl
anyDep-none (x ∷ ds) = trans (cong (_∨ anyDep none ds) (bit-none x))
  (anyDep-none ds)
  where
  bit-none : ∀ {Γ A} (x : Γ ∋ A) → bit (none {Γ}) x ≡ false
  bit-none here = refl
  bit-none (there x) = bit-none x

rerun-quiet : ∀ {Γ Δ A} (b : Bool) (e : DecEq A) (ds : Deps Γ Δ)
  (f : Env Δ → A) (v : A) (r : Step Γ) → anyDep (changed r) ds ≡ b →
  changed r ≡ none → changed (rerun b e ds f v r) ≡ none {A ∷ Γ}
rerun-quiet false e ds f v (step _ _ _) _ q = cong (false ,_) q
rerun-quiet true e ds f v (step _ _ _) d q =
  ⊥-elim (true≢false (trans (sym d)
    (trans (cong (λ m → anyDep m ds) q) (anyDep-none ds))))

-- An empty batch changes nothing ...
quiet-changes : ∀ {Γ} (G : Graph Γ) (vs : Env Γ) →
  changed (propagate G (unchanged G) vs) ≡ none
quiet-changes ∅ _ = refl
quiet-changes (signal G e) (_ , vs) = cong (false ,_) (quiet-changes G vs)
quiet-changes (computed G e ds f) (v , vs) =
  rerun-quiet (anyDep (changed (propagate G (unchanged G) vs)) ds) e ds f v
    (propagate G (unchanged G) vs) refl (quiet-changes G vs)

demand-none : ∀ {Γ} (G : Graph Γ) → demand G none ≡ none
demand-none ∅ = refl
demand-none (signal G _) = cong (false ,_) (demand-none G)
demand-none (computed G _ ds _) =
  cong₂ _,_ (anyDep-none ds) (demand-none G)

positions-none : ∀ Γ → positions (none {Γ}) ≡ []
positions-none [] = refl
positions-none (_ ∷ Γ) = positions-none Γ

-- ... and recomputes nothing.
quiet-log : ∀ {Γ} (G : Graph Γ) (vs : Env Γ) →
  log (propagate G (unchanged G) vs) ≡ []
quiet-log {Γ} G vs = trans (log-demand G (unchanged G) vs)
  (trans (cong (λ m → positions {Γ} (demand G m)) (quiet-changes G vs))
    (trans (cong (positions {Γ}) (demand-none G)) (positions-none Γ)))

------------------------------------------------------------------------
-- Writes and batches

-- The written value of a source signal.
current : ∀ {Γ A} {G : Graph Γ} → Source G A → Sources G → A
current this (v , _) = v
current (past-signal x) (_ , s) = current x s
current (past-computed x) s = current x s

-- Reading a source node returns its written value.
read-source : ∀ {Γ A} {G : Graph Γ} (x : Source G A) (s : Sources G) →
  lookup (eval G s) (node x) ≡ current x s
read-source this (_ , _) = refl
read-source (past-signal x) (_ , s) = read-source x s
read-source {G = computed G _ _ _} (past-computed x) s = read-source x s

written : ∀ {Γ A} {G : Graph Γ} (x : Source G A) (w : A) (p : Patch G)
  (s : Sources G) → current x (apply G (write x w p) s) ≡ w
written this w (_ , _) (_ , _) = refl
written {G = signal G _} (past-signal x) w (nothing , p) (_ , s) =
  written x w p s
written {G = signal G _} (past-signal x) w (just _ , p) (_ , s) =
  written x w p s
written {G = computed G _ _ _} (past-computed x) w p s = written x w p s

-- After a batch that writes `w` to `x`, reading `x` returns `w`.
read-after-write : ∀ {Γ A} {G : Graph Γ} (x : Source G A) (w : A)
  (p : Patch G) (s : Sources G) →
  lookup (values (propagate G (write x w p) (eval G s))) (node x) ≡ w
read-after-write {G = G} x w p s =
  trans (cong (λ vs → lookup vs (node x))
      (Agrees.consistent (sweep G s (write x w p))))
    (trans (read-source x (apply G (write x w p) s)) (written x w p s))

-- The last write to a signal in a batch wins.
last-write-wins : ∀ {Γ A} {G : Graph Γ} (x : Source G A) (v w : A)
  (p : Patch G) → write x w (write x v p) ≡ write x w p
last-write-wins this v w (_ , _) = refl
last-write-wins (past-signal x) v w (m , p) =
  cong (m ,_) (last-write-wins x v w p)
last-write-wins (past-computed x) v w p = last-write-wins x v w p

-- A write together with the signal it targets.
infix 6 _←_

data Write {Γ} (G : Graph Γ) : Set₁ where
  _←_ : ∀ {A} → Source G A → A → Write G

-- Record writes in order.
batch : ∀ {Γ} {G : Graph Γ} → List (Write G) → Patch G → Patch G
batch [] p = p
batch ((x ← v) ∷ ws) p = batch ws (write x v p)

-- One patch followed by another: a write in the second replaces one in the
-- first.
then : ∀ {Γ} (G : Graph Γ) → Patch G → Patch G → Patch G
then ∅ _ _ = tt
then (signal G _) (m , p) (nothing , q) = m , then G p q
then (signal G _) (_ , p) (just w , q) = just w , then G p q
then (computed G _ _ _) p q = then G p q

apply-then : ∀ {Γ} (G : Graph Γ) (p q : Patch G) (s : Sources G) →
  apply G (then G p q) s ≡ apply G q (apply G p s)
apply-then ∅ _ _ _ = refl
apply-then (signal G _) (nothing , p) (nothing , q) (v , s) =
  cong (v ,_) (apply-then G p q s)
apply-then (signal G _) (just w , p) (nothing , q) (v , s) =
  cong (w ,_) (apply-then G p q s)
apply-then (signal G _) (nothing , p) (just w , q) (v , s) =
  cong (w ,_) (apply-then G p q s)
apply-then (signal G _) (just _ , p) (just w , q) (v , s) =
  cong (w ,_) (apply-then G p q s)
apply-then (computed G _ _ _) p q s = apply-then G p q s

-- Batching is invisible to readers: one sweep over two batches combined
-- leaves the same values as two sweeps in turn. The combined sweep visits
-- each node once, where two sweeps may recompute a node twice.
batch-equivalent : ∀ {Γ} (G : Graph Γ) (s : Sources G) (p q : Patch G) →
  values (propagate G (then G p q) (eval G s)) ≡
  values (propagate G q (values (propagate G p (eval G s))))
batch-equivalent G s p q =
  trans (Agrees.consistent (sweep G s (then G p q)))
    (trans (cong (eval G) (apply-then G p q s))
      (sym (trans
        (cong (λ vs → values (propagate G q vs))
          (Agrees.consistent (sweep G s p)))
        (Agrees.consistent (sweep G (apply G p s) q)))))
