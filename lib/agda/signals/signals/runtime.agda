{-# OPTIONS --safe --without-K #-}

-- The runtime state of a signal graph, passed explicitly from operation to
-- operation so that a backend can keep it in one mutable store.
--
-- Effects subscribe to graph nodes. A commit sweeps a batch through the
-- graph and then runs, once each, the effects with a changed dependency.
-- The subscription table is kept beside the effects, as alien-signals keeps
-- links between a node and its subscribers, and disposing an effect removes
-- every link it owns.
module signals.runtime where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using
  (List; []; _∷_; _++_; All; All-++; All-weaken; ++-assoc; ++-identityʳ)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.nat using
  (ℕ; zero; suc; _==ℕ_; _≤_; s≤s; _<_; ≤-step; ≤-refl)
open import signals.graph using
  ( Ctx; Env; Deps; []; _∷_; select; position; Graph; Sources; eval; Patch
  ; apply; propagate; Step; values; changed; anyDep; sweep; Agrees; Mask
  )

------------------------------------------------------------------------
-- Effects and subscriptions

-- An effect reads some nodes and produces a command for the host, such as a
-- DOM operation.
record Effect (Γ : Ctx) (C : Set) : Set₁ where
  constructor effect
  field
    {inputs} : Ctx
    reads : Deps Γ inputs
    run : Env inputs → C

record Entry (Γ : Ctx) (C : Set) : Set₁ where
  constructor entry
  field
    id : ℕ
    body : Effect Γ C

open Entry public using (id; body)

-- A subscription: effect `owner` depends on the node at `source`.
record Link : Set where
  constructor link
  field
    owner : ℕ
    source : ℕ

open Link public using (owner; source)

sources-of : ∀ {Γ Δ} → Deps Γ Δ → List ℕ
sources-of [] = []
sources-of (x ∷ ds) = position x ∷ sources-of ds

owned : ℕ → List ℕ → List Link
owned k [] = []
owned k (n ∷ ns) = link k n ∷ owned k ns

links-of : ∀ {Γ C} → Entry Γ C → List Link
links-of (entry k (effect ds _)) = owned k (sources-of ds)

table : ∀ {Γ C} → List (Entry Γ C) → List Link
table [] = []
table (e ∷ es) = links-of e ++ table es

record Runtime {Γ} (G : Graph Γ) (C : Set) : Set₁ where
  constructor runtime
  field
    sources : Sources G
    cache : Env Γ
    entries : List (Entry Γ C)
    links : List Link
    fresh : ℕ

open Runtime public using (sources; cache; entries; links; fresh)

-- The cache agrees with the sources, and the subscription table lists
-- exactly the dependencies of the live effects.
record Coherent {Γ} {G : Graph Γ} {C} (rt : Runtime G C) : Set where
  constructor coherent
  field
    consistent : cache rt ≡ eval G (sources rt)
    subscribed : links rt ≡ table (entries rt)

------------------------------------------------------------------------
-- Operations

start : ∀ {Γ} (G : Graph Γ) {C} → Sources G → Runtime G C
start G s = runtime s (eval G s) [] [] zero

-- A command together with the effect that produced it.
Output : Set → Set
Output C = List (ℕ × C)

-- Run an effect against the current values.
perform : ∀ {Γ C} → Env Γ → Entry Γ C → ℕ × C
perform vs (entry k (effect ds f)) = k , f (select ds vs)

-- Subscribing runs the effect once, as an alien-signals effect does.
subscribe : ∀ {Γ} {G : Graph Γ} {C} → Effect Γ C → Runtime G C →
  Runtime G C × Output C
subscribe eff (runtime s vs es ls k) =
  runtime s vs (es ++ (entry k eff ∷ [])) (ls ++ links-of (entry k eff)) (suc k)
  , perform vs (entry k eff) ∷ []

-- Keep the element unless the test says to drop it.
drop-if : ∀ {a} {A : Set a} → Bool → A → List A → List A
drop-if true _ xs = xs
drop-if false x xs = x ∷ xs

keep-entry : ∀ {Γ C} → ℕ → List (Entry Γ C) → List (Entry Γ C)
keep-entry k [] = []
keep-entry k (e ∷ es) = drop-if (id e ==ℕ k) e (keep-entry k es)

keep-link : ℕ → List Link → List Link
keep-link k [] = []
keep-link k (l ∷ ls) = drop-if (owner l ==ℕ k) l (keep-link k ls)

dispose : ∀ {Γ} {G : Graph Γ} {C} → ℕ → Runtime G C → Runtime G C
dispose j (runtime s vs es ls k) =
  runtime s vs (keep-entry j es) (keep-link j ls) k

-- Matching on the decision keeps a strict backend from running an effect
-- whose dependencies did not change.
emit-if : ∀ {Γ C} → Bool → Env Γ → Entry Γ C → Output C → Output C
emit-if true vs e out = perform vs e ∷ out
emit-if false vs e out = out

-- The effects with a changed dependency, in subscription order, run
-- against the given values.
fire : ∀ {Γ C} → Mask Γ → Env Γ → List (Entry Γ C) → Output C
fire m vs [] = []
fire m vs (e ∷ es) =
  emit-if (anyDep m (Effect.reads (body e))) vs e (fire m vs es)

settle : ∀ {Γ} {G : Graph Γ} {C} → Patch G → Runtime G C → Step Γ →
  Runtime G C × Output C
settle {G = G} p (runtime s _ es ls k) r =
  runtime (apply G p s) (values r) es ls k , fire (changed r) (values r) es

commit : ∀ {Γ} {G : Graph Γ} {C} → Patch G → Runtime G C →
  Runtime G C × Output C
commit {G = G} p rt = settle p rt (propagate G p (cache rt))

data Op {Γ} (G : Graph Γ) (C : Set) : Set₁ where
  commit-op : Patch G → Op G C
  subscribe-op : Effect Γ C → Op G C
  dispose-op : ℕ → Op G C

step-op : ∀ {Γ} {G : Graph Γ} {C} → Op G C → Runtime G C →
  Runtime G C × Output C
step-op (commit-op p) rt = commit p rt
step-op (subscribe-op eff) rt = subscribe eff rt
step-op (dispose-op j) rt = dispose j rt , []

after : ∀ {Γ} {G : Graph Γ} {C} → Output C → Runtime G C × Output C →
  Runtime G C × Output C
after out (rt , out′) = rt , out ++ out′

-- Run operations in turn and collect what they output.
run-ops : ∀ {Γ} {G : Graph Γ} {C} → List (Op G C) → Runtime G C →
  Runtime G C × Output C
continue : ∀ {Γ} {G : Graph Γ} {C} → List (Op G C) →
  Runtime G C × Output C → Runtime G C × Output C

run-ops [] rt = rt , []
run-ops (o ∷ os) rt = continue os (step-op o rt)

continue os (rt , out) = after out (run-ops os rt)

------------------------------------------------------------------------
-- Facts about natural-number tests

-- Natural-number equality tests.
==-< : ∀ {j k} → j < k → (k ==ℕ j) ≡ false
==-< {zero} {suc zero} (s≤s _) = refl
==-< {zero} {suc (suc k)} (s≤s _) = refl
==-< {suc j} {suc k} (s≤s j<k) = ==-< j<k

------------------------------------------------------------------------
-- Coherence is preserved by every operation

table-snoc : ∀ {Γ C} (es : List (Entry Γ C)) (e : Entry Γ C) →
  table (es ++ (e ∷ [])) ≡ table es ++ links-of e
table-snoc [] e = ++-identityʳ (links-of e)
table-snoc (x ∷ es) e =
  trans (cong (links-of x ++_) (table-snoc es e))
    (sym (++-assoc (links-of x) (table es) (links-of e)))

keep-link-++ : ∀ j (xs ys : List Link) →
  keep-link j (xs ++ ys) ≡ keep-link j xs ++ keep-link j ys
keep-link-++ j [] ys = refl
keep-link-++ j (l ∷ xs) ys = split (owner l ==ℕ j)
  where
  split : ∀ b → drop-if b l (keep-link j (xs ++ ys)) ≡
    drop-if b l (keep-link j xs) ++ keep-link j ys
  split true = keep-link-++ j xs ys
  split false = cong (l ∷_) (keep-link-++ j xs ys)

-- Disposing of `j` removes all of `j`'s links and keeps all others.
owned-gone : ∀ j k ns → (k ==ℕ j) ≡ true → keep-link j (owned k ns) ≡ []
owned-gone j k [] _ = refl
owned-gone j k (n ∷ ns) eq =
  trans (cong (λ b → drop-if b (link k n) (keep-link j (owned k ns))) eq)
    (owned-gone j k ns eq)

owned-kept : ∀ j k ns → (k ==ℕ j) ≡ false →
  keep-link j (owned k ns) ≡ owned k ns
owned-kept j k [] _ = refl
owned-kept j k (n ∷ ns) eq =
  trans (cong (λ b → drop-if b (link k n) (keep-link j (owned k ns))) eq)
    (cong (link k n ∷_) (owned-kept j k ns eq))

keep-table : ∀ {Γ C} j (es : List (Entry Γ C)) →
  keep-link j (table es) ≡ table (keep-entry j es)
keep-table j [] = refl
keep-table j (entry k (effect ds f) ∷ es) = split (k ==ℕ j) refl
  where
  split : ∀ b → (k ==ℕ j) ≡ b →
    keep-link j (owned k (sources-of ds) ++ table es) ≡
      table (drop-if b (entry k (effect ds f)) (keep-entry j es))
  split true eq =
    trans (keep-link-++ j (owned k (sources-of ds)) (table es))
      (trans (cong (_++ keep-link j (table es))
          (owned-gone j k (sources-of ds) eq))
        (keep-table j es))
  split false eq =
    trans (keep-link-++ j (owned k (sources-of ds)) (table es))
      (cong₂ _++_ (owned-kept j k (sources-of ds) eq) (keep-table j es))

------------------------------------------------------------------------
-- Well-formed runtimes

ids : ∀ {Γ C} → List (Entry Γ C) → List ℕ
ids [] = []
ids (e ∷ es) = id e ∷ ids es

emitted : ∀ {C} → Output C → List ℕ
emitted [] = []
emitted (o ∷ os) = fst o ∷ emitted os

data Distinct : List ℕ → Set where
  [] : Distinct []
  _∷_ : ∀ {n ns} → All (λ m → (m ==ℕ n) ≡ false) ns → Distinct ns →
    Distinct (n ∷ ns)

data Sublist : List ℕ → List ℕ → Set where
  [] : Sublist [] []
  skip : ∀ {xs ys y} → Sublist xs ys → Sublist xs (y ∷ ys)
  keep : ∀ {xs ys x} → Sublist xs ys → Sublist (x ∷ xs) (x ∷ ys)

sublist-all : ∀ {P : ℕ → Set} {xs ys} → Sublist xs ys → All P ys → All P xs
sublist-all [] [] = []
sublist-all (skip s) (_ ∷ a) = sublist-all s a
sublist-all (keep s) (p ∷ a) = p ∷ sublist-all s a

sublist-distinct : ∀ {xs ys} → Sublist xs ys → Distinct ys → Distinct xs
sublist-distinct [] [] = []
sublist-distinct (skip s) (_ ∷ d) = sublist-distinct s d
sublist-distinct (keep s) (a ∷ d) = sublist-all s a ∷ sublist-distinct s d

ids-snoc : ∀ {Γ C} (es : List (Entry Γ C)) e →
  ids (es ++ (e ∷ [])) ≡ ids es ++ (id e ∷ [])
ids-snoc [] e = refl
ids-snoc (x ∷ es) e = cong (id x ∷_) (ids-snoc es e)

distinct-snoc : ∀ {k ns} → All (λ m → m < k) ns → Distinct ns →
  Distinct (ns ++ (k ∷ []))
distinct-snoc [] [] = [] ∷ []
distinct-snoc (n<k ∷ below) (a ∷ d) =
  All-++ a (==-< n<k ∷ []) ∷ distinct-snoc below d

keep-sublist : ∀ {Γ C} j (es : List (Entry Γ C)) →
  Sublist (ids (keep-entry j es)) (ids es)
keep-sublist j [] = []
keep-sublist j (e ∷ es) = split (id e ==ℕ j)
  where
  split : ∀ b → Sublist (ids (drop-if b e (keep-entry j es))) (id e ∷ ids es)
  split true = skip (keep-sublist j es)
  split false = keep (keep-sublist j es)

record WellFormed {Γ} {G : Graph Γ} {C} (rt : Runtime G C) : Set where
  constructor well-formed
  field
    consistent : cache rt ≡ eval G (sources rt)
    subscribed : links rt ≡ table (entries rt)
    issued : All (λ m → m < fresh rt) (ids (entries rt))
    distinct : Distinct (ids (entries rt))

start-well-formed : ∀ {Γ} (G : Graph Γ) {C} (s : Sources G) →
  WellFormed (start G {C} s)
start-well-formed G s = well-formed refl refl [] []

commit-well-formed : ∀ {Γ} {G : Graph Γ} {C} (p : Patch G)
  (rt : Runtime G C) → WellFormed rt → WellFormed (fst (commit p rt))
commit-well-formed {G = G} p (runtime s _ es ls k)
  (well-formed refl sub iss dis) =
  well-formed (Agrees.consistent (sweep G s p)) sub iss dis

<-suc : ∀ n → n < suc n
<-suc n = ≤-refl

subscribe-well-formed : ∀ {Γ} {G : Graph Γ} {C} (eff : Effect Γ C)
  (rt : Runtime G C) → WellFormed rt → WellFormed (fst (subscribe eff rt))
subscribe-well-formed eff (runtime s vs es ls k) (well-formed ok sub iss dis) =
  well-formed ok
    (trans (cong (_++ links-of (entry k eff)) sub)
      (sym (table-snoc es (entry k eff))))
    (subst-ids (All-++ (All-weaken ≤-step iss) (<-suc k ∷ [])))
    (subst-dis (distinct-snoc iss dis))
  where
  subst-ids : All (λ m → m < suc k) (ids es ++ (k ∷ [])) →
    All (λ m → m < suc k) (ids (es ++ (entry k eff ∷ [])))
  subst-ids a = transport (sym (ids-snoc es (entry k eff))) a
    where
    transport : ∀ {xs ys} → xs ≡ ys → All (λ m → m < suc k) xs →
      All (λ m → m < suc k) ys
    transport refl a = a
  subst-dis : Distinct (ids es ++ (k ∷ [])) →
    Distinct (ids (es ++ (entry k eff ∷ [])))
  subst-dis d = transport (sym (ids-snoc es (entry k eff))) d
    where
    transport : ∀ {xs ys} → xs ≡ ys → Distinct xs → Distinct ys
    transport refl d = d

dispose-well-formed : ∀ {Γ} {G : Graph Γ} {C} j (rt : Runtime G C) →
  WellFormed rt → WellFormed (dispose j rt)
dispose-well-formed j (runtime s vs es _ k) (well-formed ok refl iss dis) =
  well-formed ok (keep-table j es) (sublist-all (keep-sublist j es) iss)
    (sublist-distinct (keep-sublist j es) dis)

step-well-formed : ∀ {Γ} {G : Graph Γ} {C} (o : Op G C) (rt : Runtime G C) →
  WellFormed rt → WellFormed (fst (step-op o rt))
step-well-formed (commit-op p) rt w = commit-well-formed p rt w
step-well-formed (subscribe-op eff) rt w = subscribe-well-formed eff rt w
step-well-formed (dispose-op j) rt w = dispose-well-formed j rt w

------------------------------------------------------------------------
-- Effects see glitch-free values and run at most once per commit

-- A commit runs its effects against the values a fresh evaluation of the
-- new sources gives, never against a partly updated graph.
commit-reads-fresh : ∀ {Γ} {G : Graph Γ} {C} (p : Patch G)
  (rt : Runtime G C) → WellFormed rt →
  snd (commit p rt) ≡
    fire (changed (propagate G p (cache rt))) (eval G (apply G p (sources rt)))
      (entries rt)
commit-reads-fresh {G = G} p (runtime s _ es ls k) (well-formed refl _ _ _) =
  cong (λ vs → fire (changed (propagate G p (eval G s))) vs es)
    (Agrees.consistent (sweep G s p))

fire-sublist : ∀ {Γ C} (m : Mask Γ) (vs : Env Γ) (es : List (Entry Γ C)) →
  Sublist (emitted (fire m vs es)) (ids es)
fire-sublist m vs [] = []
fire-sublist m vs (e ∷ es) = split (anyDep m (Effect.reads (body e)))
  where
  perform-id : ∀ (e : Entry _ _) → fst (perform vs e) ≡ id e
  perform-id (entry _ (effect _ _)) = refl
  split : ∀ b → Sublist (emitted (emit-if b vs e (fire m vs es))) (id e ∷ ids es)
  split true = head (perform-id e) (fire-sublist m vs es)
    where
    head : ∀ {n xs} → n ≡ id e → Sublist xs (ids es) →
      Sublist (n ∷ xs) (id e ∷ ids es)
    head refl s = keep s
  split false = skip (fire-sublist m vs es)

-- An effect runs at most once per commit.
fire-once : ∀ {Γ C} (m : Mask Γ) (vs : Env Γ) (es : List (Entry Γ C)) →
  Distinct (ids es) → Distinct (emitted (fire m vs es))
fire-once m vs es = sublist-distinct (fire-sublist m vs es)

commit-once : ∀ {Γ} {G : Graph Γ} {C} (p : Patch G) (rt : Runtime G C) →
  WellFormed rt → Distinct (emitted (snd (commit p rt)))
commit-once {G = G} p (runtime s vs es ls k) w =
  fire-once (changed (propagate G p vs)) (values (propagate G p vs)) es
    (WellFormed.distinct w)

------------------------------------------------------------------------
-- Disposal is permanent

Silent : ∀ {C} → ℕ → Output C → Set
Silent j out = All (λ m → (m ==ℕ j) ≡ false) (emitted out)

-- Effect `j` is gone: no entry, no subscription, and no later id reuses it.
record Gone {Γ} {G : Graph Γ} {C} (j : ℕ) (rt : Runtime G C) : Set where
  constructor gone
  field
    no-entry : All (λ m → (m ==ℕ j) ≡ false) (ids (entries rt))
    no-link : All (λ l → (owner l ==ℕ j) ≡ false) (links rt)
    retired : j < fresh rt

keep-entry-clean : ∀ {Γ C} j (es : List (Entry Γ C)) →
  All (λ m → (m ==ℕ j) ≡ false) (ids (keep-entry j es))
keep-entry-clean j [] = []
keep-entry-clean j (e ∷ es) = split (id e ==ℕ j) refl
  where
  split : ∀ b → (id e ==ℕ j) ≡ b →
    All (λ m → (m ==ℕ j) ≡ false) (ids (drop-if b e (keep-entry j es)))
  split true _ = keep-entry-clean j es
  split false eq = eq ∷ keep-entry-clean j es

keep-link-clean : ∀ j (ls : List Link) →
  All (λ l → (owner l ==ℕ j) ≡ false) (keep-link j ls)
keep-link-clean j [] = []
keep-link-clean j (l ∷ ls) = split (owner l ==ℕ j) refl
  where
  split : ∀ b → (owner l ==ℕ j) ≡ b →
    All (λ l → (owner l ==ℕ j) ≡ false) (drop-if b l (keep-link j ls))
  split true _ = keep-link-clean j ls
  split false eq = eq ∷ keep-link-clean j ls

keep-link-all : ∀ {P : Link → Set} j (ls : List Link) → All P ls →
  All P (keep-link j ls)
keep-link-all j [] [] = []
keep-link-all {P} j (l ∷ ls) (p ∷ a) = split (owner l ==ℕ j)
  where
  split : ∀ b → All P (drop-if b l (keep-link j ls))
  split true = keep-link-all j ls a
  split false = p ∷ keep-link-all j ls a

-- After disposal no subscription and no entry of `j` remains.
dispose-gone : ∀ {Γ} {G : Graph Γ} {C} j (rt : Runtime G C) →
  j < fresh rt → Gone j (dispose j rt)
dispose-gone j (runtime s vs es ls k) j<k =
  gone (keep-entry-clean j es) (keep-link-clean j ls) j<k

owned-clean : ∀ {j k} → (k ==ℕ j) ≡ false → ∀ ns →
  All (λ l → (owner l ==ℕ j) ≡ false) (owned k ns)
owned-clean _ [] = []
owned-clean k≢j (n ∷ ns) = k≢j ∷ owned-clean k≢j ns

fire-silent : ∀ {Γ C} j (m : Mask Γ) (vs : Env Γ) (es : List (Entry Γ C)) →
  All (λ n → (n ==ℕ j) ≡ false) (ids es) → Silent j (fire m vs es)
fire-silent j m vs es a = sublist-all (fire-sublist m vs es) a

step-gone : ∀ {Γ} {G : Graph Γ} {C} j (o : Op G C) (rt : Runtime G C) →
  Gone j rt → Gone j (fst (step-op o rt)) × Silent j (snd (step-op o rt))
step-gone {G = G} j (commit-op p) (runtime s vs es ls k) (gone ne nl r) =
  gone ne nl r ,
  fire-silent j (changed (propagate G p vs)) (values (propagate G p vs)) es ne
step-gone j (subscribe-op eff) (runtime s vs es ls k) (gone ne nl r) =
  gone (transport (sym (ids-snoc es (entry k eff))) (All-++ ne (==-< r ∷ [])))
    (All-++ nl (owned-clean (==-< r) (sources-of (Effect.reads eff))))
    (≤-step r)
  , ==-< r ∷ []
  where
  transport : ∀ {xs ys} → xs ≡ ys → All (λ m → (m ==ℕ j) ≡ false) xs →
    All (λ m → (m ==ℕ j) ≡ false) ys
  transport refl a = a
step-gone j (dispose-op i) (runtime s vs es ls k) (gone ne nl r) =
  gone (sublist-all (keep-sublist i es) ne) (keep-link-all i ls nl) r , []

-- Once disposed, an effect never runs again, whatever operations follow.
gone-forever : ∀ {Γ} {G : Graph Γ} {C} j (os : List (Op G C))
  (rt : Runtime G C) → Gone j rt →
  Gone j (fst (run-ops os rt)) × Silent j (snd (run-ops os rt))
gone-forever j [] rt g = g , []
gone-forever j (o ∷ os) rt g with step-gone j o rt g
... | g′ , quiet with gone-forever j os (fst (step-op o rt)) g′
...   | g″ , quiet′ = g″ , all-emitted (snd (step-op o rt)) quiet quiet′
  where
  all-emitted : ∀ {C} (out : Output C) {out′ : Output C} → Silent j out →
    Silent j out′ → Silent j (out ++ out′)
  all-emitted [] _ q = q
  all-emitted (o ∷ out) (p ∷ ps) q = p ∷ all-emitted out ps q

-- Disposing of an issued effect silences it for good.
disposed-silent : ∀ {Γ} {G : Graph Γ} {C} j (os : List (Op G C))
  (rt : Runtime G C) → j < fresh rt →
  Silent j (snd (run-ops (dispose-op j ∷ os) rt))
disposed-silent j os rt j<k =
  snd (gone-forever j os (dispose j rt) (dispose-gone j rt j<k))
