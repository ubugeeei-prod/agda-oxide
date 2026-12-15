{-# OPTIONS --safe --without-K --erasure #-}

module ui.compile_lists (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (DecEq)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; length; _∈_)
open import prelude.logic using (⊤; tt; ⊥; _×_; _,_; fst; snd)
open import prelude.maybe using (nothing; just)
open import prelude.nat using (ℕ; suc; _+_; _≟ℕ_)
open import signals.graph using (Ctx; Env; Mask; Changes; positions)
open import signals.dynamic using
  ( Reader; Agree; values; changed; deps; log; demand; determined; meets
  )
  renaming (value to result; run to evaluate)
open import ui.availability using (ready; mayWait; _⊔_)
open import ui.dom using (Node)
open import ui.html using (tag-name)
open import ui.keyed using (Entry; reconcile; keeps-nodes) renaming (lookup to node-of)
open import ui.core Backend using
  ( View; text; show; element; void; switch; each; suspense; catch; island; nested; for
  ; Children; []; _∷_
  )
open import ui.ssr_render Backend using
  ( Id; waiting; value; failed; Avail; status; map-avail; both; current; render; children
  ; items; choose; pick; settle; text-node; listed; map-status; pair-status; element-node
  ; void-node; concatenate; second; widen-left; widen-right
  )
open import ui.compile_readers Backend using
  ( Cells; Ref; signal-at; view-at; children-at; signal-reader; signal-read
  ; drawn-setup
  )
open import ui.compile_templates Backend using
  ( top; Template; Templates; static; bind-text; tag; void-tag; branch; region; boundary
  ; listing; []; _∷_; Item; item; Table; table; Mounted; mounted; fill-items; compile
  ; compile-props; compile-children; holes; fill-env; fill-env-attributes; fill-env-list
  ; rest; Tables; Tables-list; fill; fill-attributes; fill-list; fill-branch; fill-pick
  ; condition; fill-settle; rest-fill; rest-fill-list; compiled-props
  )
open import ui.compile_graph Backend using
  ( wiring; cache-at; reads-at; sweep-mount; cache-fill; swept; sweep-log
  ; quiet-agree; agree-quiet; agree-along
  )

------------------------------------------------------------------------
-- Mounting and refreshing the items of a list

-- What a pass over the tables reran.
data Rerun : Set where
  -- A list reran its reader and reconciled its items.
  relisted : Rerun
  -- The item at a node reran the holes at these positions of its graph.
  item-reran : ℕ → List ℕ → Rerun

rerun-of : ℕ → List ℕ → List Rerun
rerun-of node [] = []
rerun-of node (l ∷ ls) = item-reran node (l ∷ ls) ∷ []

-- A pass over the tables gives the new tables, the next unused node and
-- what it reran.
record Pass (X : Set) : Set where
  constructor pass
  field
    made : X
    free : ℕ
    reran : List Rerun

pass-pair : ∀ {X Y : Set} → Pass X → (ℕ → Pass Y) → Pass (X × Y)
pass-pair a k =
  pass (Pass.made a , Pass.made (k (Pass.free a))) (Pass.free (k (Pass.free a)))
    (Pass.reran a ++ Pass.reran (k (Pass.free a)))

mount-pair : ∀ {X Y : Set} → X × ℕ → (ℕ → Y × ℕ) → (X × Y) × ℕ
mount-pair a k = (fst a , fst (k (snd a))) , snd (k (snd a))

-- The keys of a list's elements, from their positions and values.
keys : ∀ {A K : Set} → (ℕ → A → K) → ℕ → List A → List K
keys key i [] = []
keys key i (x ∷ xs) = key i x ∷ keys key (suc i) xs

-- The elements a list reader gives at the cells; a list that waits has none.
elements : ∀ {Γ} p {A} → Reader Γ (Avail p (List A)) → Env Γ → List A
elements p r e = listed (status p (result r e))

-- The (key, node) entries of the items.
entries : ∀ {A K : Set} {M : A → Set} → List (Item A K M) → List (Entry K)
entries [] = []
entries (i ∷ is) = Item.entry i ∷ entries is

-- Mount each element at its entry. The nested lists of the items number
-- their nodes from `n`.
place : ∀ {A K : Set} {M : A → Set} → (∀ x → ℕ → M x × ℕ) → List A →
  List (Entry K) → ℕ → List (Item A K M) × ℕ
place start [] _ n = [] , n
place start (_ ∷ _) [] n = [] , n
place start (x ∷ xs) (en ∷ ens) n =
  (item x en (fst (start x n)) ∷ fst (place start xs ens (snd (start x n)))) ,
  snd (place start xs ens (snd (start x n)))

-- Read the list again and reconcile its items with the old entries: an
-- element whose key was shown keeps that key's node, and a new key takes
-- a fresh one. Every item is mounted from scratch.
relist : ∀ {Γ p} {A K : Set} {M : A → Set} → (ℕ → A → K) → DecEq K →
  Reader Γ (Avail p (List A)) → (∀ x → ℕ → M x × ℕ) → Env Γ → List (Entry K) →
  ℕ → Table Γ p A K M × ℕ
relist {p = p} key eq r start e old n =
  table (fst (evaluate r e)) (snd (evaluate r e))
    (fst (place start (elements p r e) (reconcile eq old (keys key 0 (elements p r e)) n)
      (n + length (elements p r e)))) ,
  snd (place start (elements p r e) (reconcile eq old (keys key 0 (elements p r e)) n)
    (n + length (elements p r e)))

-- Sweep every item with its own state, keeping the list and its entries.
cons-item : ∀ {A K : Set} {M : A → Set} (x : A) → Entry K → Pass (M x) →
  (ℕ → Pass (List (Item A K M))) → Pass (List (Item A K M))
cons-item x en s k =
  pass (item x en (Pass.made s) ∷ Pass.made (k (Pass.free s))) (Pass.free (k (Pass.free s)))
    (Pass.reran s ++ Pass.reran (k (Pass.free s)))

sweep-items : ∀ {A K : Set} {M : A → Set} → (∀ x → ℕ → M x → ℕ → Pass (M x)) →
  List (Item A K M) → ℕ → Pass (List (Item A K M))
sweep-items go [] n = pass [] n []
sweep-items go (item x en m ∷ is) n =
  cons-item x en (go x (Entry.node en) m n) (sweep-items go is)

sweep-table : ∀ {Γ p} {A K : Set} {M : A → Set} →
  (∀ x → ℕ → M x → ℕ → Pass (M x)) → Table Γ p A K M → ℕ → Pass (Table Γ p A K M)
sweep-table go tb n =
  pass (table (Table.list tb) (Table.seen tb) (Pass.made (sweep-items go (Table.members tb) n)))
    (Pass.free (sweep-items go (Table.members tb) n))
    (Pass.reran (sweep-items go (Table.members tb) n))

-- A list whose last reads met the changed cells reruns its reader and
-- reconciles; any other list sweeps its items.
revisit : ∀ {Γ p} {A K : Set} {M : A → Set} → Bool → (ℕ → A → K) → DecEq K →
  Reader Γ (Avail p (List A)) → (∀ x → ℕ → M x × ℕ) →
  (∀ x → ℕ → M x → ℕ → Pass (M x)) → Env Γ → Table Γ p A K M → ℕ →
  Pass (Table Γ p A K M)
revisit true key eq r start go e tb n =
  pass (fst (relist key eq r start e (entries (Table.members tb)) n))
    (snd (relist key eq r start e (entries (Table.members tb)) n)) (relisted ∷ [])
revisit false key eq r start go e tb n = sweep-table go tb n

-- Every element has an item, in order, and each item satisfies `P`.
Items-live : ∀ {A K : Set} {M : A → Set} → (∀ x → M x → Set) → List A →
  List (Item A K M) → Set
Items-live P [] [] = ⊤
Items-live P [] (_ ∷ _) = ⊥
Items-live P (_ ∷ _) [] = ⊥
Items-live P (x ∷ xs) (item y _ m ∷ is) = (y ≡ x) × P y m × Items-live P xs is

-- A table read at the cells `e`: its list and reads are the reader's, and
-- its items are the list's elements.
Table-live : ∀ {Γ p} {A K : Set} {M : A → Set} → Env Γ → Reader Γ (Avail p (List A)) →
  (∀ x → M x → Set) → Table Γ p A K M → Set
Table-live {p = p} e r P tb =
  (evaluate r e ≡ (Table.list tb , Table.seen tb)) ×
  Items-live P (listed (status p (Table.list tb))) (Table.members tb)

drop-suc : ∀ {m n} → suc m ≡ suc n → m ≡ n
drop-suc refl = refl

keys-length : ∀ {A K : Set} (key : ℕ → A → K) i xs → length (keys key i xs) ≡ length xs
keys-length key i [] = refl
keys-length key i (x ∷ xs) = cong suc (keys-length key (suc i) xs)

reconcile-length : ∀ {K : Set} (eq : DecEq K) old ks n →
  length (reconcile eq old ks n) ≡ length ks
reconcile-length eq old [] n = refl
reconcile-length eq old (k ∷ ks) n with node-of eq k old
... | just _ = cong suc (reconcile-length eq old ks n)
... | nothing = cong suc (reconcile-length eq old ks (suc n))

place-live : ∀ {A K : Set} {M : A → Set} (P : ∀ x → M x → Set)
  (start : ∀ x → ℕ → M x × ℕ) → (∀ x k → P x (fst (start x k))) →
  ∀ xs (ens : List (Entry K)) n →
  length ens ≡ length xs → Items-live P xs (fst (place start xs ens n))
place-live P start ok [] [] n _ = tt
place-live P start ok [] (_ ∷ _) n ()
place-live P start ok (x ∷ xs) [] n ()
place-live P start ok (x ∷ xs) (en ∷ ens) n same =
  refl , ok x n , place-live P start ok xs ens (snd (start x n)) (drop-suc same)

place-entries : ∀ {A K : Set} {M : A → Set} (start : ∀ x → ℕ → M x × ℕ) xs
  (ens : List (Entry K)) n → length ens ≡ length xs → entries (fst (place start xs ens n)) ≡ ens
place-entries start [] [] n _ = refl
place-entries start [] (_ ∷ _) n ()
place-entries start (x ∷ xs) [] n ()
place-entries start (x ∷ xs) (en ∷ ens) n same =
  cong (en ∷_) (place-entries start xs ens (snd (start x n)) (drop-suc same))

relist-live : ∀ {Γ p} {A K : Set} {M : A → Set} (key : ℕ → A → K) (eq : DecEq K)
  (r : Reader Γ (Avail p (List A))) (P : ∀ x → M x → Set)
  (start : ∀ x → ℕ → M x × ℕ) → (∀ x k → P x (fst (start x k))) → ∀ e old n →
  Table-live e r P (fst (relist key eq r start e old n))
relist-live {p = p} key eq r P start ok e old n =
  refl ,
  place-live P start ok (elements p r e) (reconcile eq old (keys key 0 (elements p r e)) n)
    (n + length (elements p r e))
    (trans (reconcile-length eq old (keys key 0 (elements p r e)) n)
      (keys-length key 0 (elements p r e)))

relist-entries : ∀ {Γ p} {A K : Set} {M : A → Set} (key : ℕ → A → K) (eq : DecEq K)
  (r : Reader Γ (Avail p (List A))) (start : ∀ x → ℕ → M x × ℕ) e old n →
  entries (Table.members (fst (relist key eq r start e old n))) ≡
    reconcile eq old (keys key 0 (elements p r e)) n
relist-entries {p = p} key eq r start e old n =
  place-entries start (elements p r e) (reconcile eq old (keys key 0 (elements p r e)) n)
    (n + length (elements p r e))
    (trans (reconcile-length eq old (keys key 0 (elements p r e)) n)
      (keys-length key 0 (elements p r e)))

sweep-live : ∀ {A K : Set} {M : A → Set} (P P′ : ∀ x → M x → Set)
  (go : ∀ x → ℕ → M x → ℕ → Pass (M x)) →
  (∀ x node m k → P x m → P′ x (Pass.made (go x node m k))) →
  ∀ xs (is : List (Item A K M)) n → Items-live P xs is →
  Items-live P′ xs (Pass.made (sweep-items go is n))
sweep-live P P′ go ok [] [] n _ = tt
sweep-live P P′ go ok [] (_ ∷ _) n ()
sweep-live P P′ go ok (x ∷ xs) [] n ()
sweep-live P P′ go ok (x ∷ xs) (item y en m ∷ is) n (same , l , ls) =
  same , ok y (Entry.node en) m n l ,
  sweep-live P P′ go ok xs is (Pass.free (go y (Entry.node en) m n)) ls

sweep-entries : ∀ {A K : Set} {M : A → Set} (go : ∀ x → ℕ → M x → ℕ → Pass (M x))
  (is : List (Item A K M)) n → entries (Pass.made (sweep-items go is n)) ≡ entries is
sweep-entries go [] n = refl
sweep-entries go (item x en m ∷ is) n =
  cong (en ∷_) (sweep-entries go is (Pass.free (go x (Entry.node en) m n)))

-- A pass keeps every table read at the new cells.
revisit-live : ∀ {Γ p} {A K : Set} {M : A → Set} (key : ℕ → A → K) (eq : DecEq K)
  (r : Reader Γ (Avail p (List A))) (P P′ : ∀ x → M x → Set)
  (start : ∀ x → ℕ → M x × ℕ) (go : ∀ x → ℕ → M x → ℕ → Pass (M x)) →
  (∀ x k → P′ x (fst (start x k))) →
  (∀ x node m k → P x m → P′ x (Pass.made (go x node m k))) →
  ∀ {cm e e′} → Changes cm e e′ → ∀ tb n → Table-live e r P tb →
  Table-live e′ r P′ (Pass.made (revisit (meets cm (Table.seen tb)) key eq r start go e′ tb n))
revisit-live {p = p} key eq r P P′ start go new kept {cm} {e} {e′} ch tb n (ok , live) =
  decide (meets cm (Table.seen tb)) refl
  where
  decide : ∀ β → meets cm (Table.seen tb) ≡ β →
    Table-live e′ r P′ (Pass.made (revisit β key eq r start go e′ tb n))
  decide true _ = relist-live key eq r P′ start new e′ (entries (Table.members tb)) n
  decide false q =
    trans (determined r (agree-along (cong snd ok) (quiet-agree cm (Table.seen tb) ch q))) ok ,
    sweep-live P P′ go kept (listed (status p (Table.list tb))) (Table.members tb) n live

-- The items' outputs join to what `ui.ssr` renders for the elements.
filled-items : ∀ {q} {@0 φ k} {A K : Set} {M : A → Set} (F : A → View Id q φ k)
  (out : ∀ x → M x → Avail q (List Node)) (P : ∀ x → M x → Set) →
  (∀ x m → P x m → out x m ≡ render (F x)) →
  ∀ xs (is : List (Item A K M)) → Items-live P xs is → fill-items out is ≡ items F xs
filled-items {ready} F out P ok [] [] _ = refl
filled-items {mayWait} F out P ok [] [] _ = refl
filled-items {ready} F out P ok [] (_ ∷ _) ()
filled-items {mayWait} F out P ok [] (_ ∷ _) ()
filled-items {ready} F out P ok (_ ∷ _) [] ()
filled-items {mayWait} F out P ok (_ ∷ _) [] ()
filled-items {ready} F out P ok (x ∷ xs) (item y en m ∷ is) (refl , l , ls) =
  cong₂ _++_ (ok y m l) (filled-items F out P ok xs is ls)
filled-items {mayWait} F out P ok (x ∷ xs) (item y en m ∷ is) (refl , l , ls) =
  cong₂ (λ a b → map-status concatenate (pair-status a b)) (ok y m l)
    (filled-items F out P ok xs is ls)

------------------------------------------------------------------------
-- Tables over the cells

module _ {Γ : Ctx} (cells : Cells Γ) where

  -- Mount a template from scratch at the cells `e`, numbering the nodes of
  -- its lists' items from `n`.
  mount : ∀ {p} (t : Template Γ p) → Env Γ → ℕ → Tables t × ℕ
  mount-list : ∀ {p} (ts : Templates Γ p) → Env Γ → ℕ → Tables-list ts × ℕ
  mount-item : ∀ {p} (t : Template Γ p) → Env Γ → ℕ → Mounted (holes t Γ) (Tables t) × ℕ

  mount (static _) e n = tt , n
  mount (bind-text _) e n = tt , n
  mount (tag _ _ ts) e n = mount-list ts e n
  mount (void-tag _ _) e n = tt , n
  mount (branch _ a b) e n = mount-pair (mount a e n) (mount b e)
  mount (region _) e n = tt , n
  mount (boundary f c) e n = mount-pair (mount f e n) (mount c e)
  mount (listing key eq r g) e n = relist key eq r (λ x → mount-item (g x) e) e [] n

  mount-list [] e n = tt , n
  mount-list (t ∷ ts) e n = mount-pair (mount t e n) (mount-list ts e)

  mount-item t e n =
    mounted (cache-at cells t e) (reads-at cells t e) (fst (mount t e n)) , snd (mount t e n)

  -- The pass over the tables once the cells hold `e`; `cm` marks the cells
  -- that changed. A list reruns its reader only if its last reads meet
  -- `cm`; otherwise each item sweeps its own graph.
  refresh : ∀ {p} (t : Template Γ p) → Mask Γ → Env Γ → Tables t → ℕ → Pass (Tables t)
  refresh-list : ∀ {p} (ts : Templates Γ p) → Mask Γ → Env Γ → Tables-list ts → ℕ →
    Pass (Tables-list ts)
  refresh-item : ∀ {p} (t : Template Γ p) → Mask Γ → Env Γ → ℕ →
    Mounted (holes t Γ) (Tables t) → ℕ → Pass (Mounted (holes t Γ) (Tables t))

  refresh (static _) cm e tb n = pass tt n []
  refresh (bind-text _) cm e tb n = pass tt n []
  refresh (tag _ _ ts) cm e tb n = refresh-list ts cm e tb n
  refresh (void-tag _ _) cm e tb n = pass tt n []
  refresh (branch _ a b) cm e tb n = pass-pair (refresh a cm e (fst tb) n) (refresh b cm e (snd tb))
  refresh (region _) cm e tb n = pass tt n []
  refresh (boundary f c) cm e tb n =
    pass-pair (refresh f cm e (fst tb) n) (refresh c cm e (snd tb))
  refresh (listing key eq r g) cm e tb n =
    revisit (meets cm (Table.seen tb)) key eq r (λ x → mount-item (g x) e)
      (λ x node m k → refresh-item (g x) cm e node m k) e tb n

  refresh-list [] cm e tb n = pass tt n []
  refresh-list (t ∷ ts) cm e tb n =
    pass-pair (refresh t cm e (fst tb) n) (refresh-list ts cm e (snd tb))

  -- An item sweeps its graph, logging the holes it reran under its node,
  -- then refreshes its own lists.
  refresh-item t cm e node m k =
    pass
      (mounted (values (sweep-mount cells t e (Mounted.cached m) (Mounted.recorded m)))
        (deps (sweep-mount cells t e (Mounted.cached m) (Mounted.recorded m)))
        (Pass.made (refresh t cm e (Mounted.inner m) k)))
      (Pass.free (refresh t cm e (Mounted.inner m) k))
      (rerun-of node (log (sweep-mount cells t e (Mounted.cached m) (Mounted.recorded m))) ++
        Pass.reran (refresh t cm e (Mounted.inner m) k))

  -- Every table of a template agrees with the cells `e`, and every mounted
  -- item's graph is the graph evaluated from scratch.
  Live : ∀ {p} (t : Template Γ p) → Env Γ → Tables t → Set
  Live-list : ∀ {p} (ts : Templates Γ p) → Env Γ → Tables-list ts → Set
  Mount-live : ∀ {p} (t : Template Γ p) → Env Γ → Mounted (holes t Γ) (Tables t) → Set

  Live (static _) _ _ = ⊤
  Live (bind-text _) _ _ = ⊤
  Live (tag _ _ ts) e tb = Live-list ts e tb
  Live (void-tag _ _) _ _ = ⊤
  Live (branch _ a b) e tb = Live a e (fst tb) × Live b e (snd tb)
  Live (region _) _ _ = ⊤
  Live (boundary f c) e tb = Live f e (fst tb) × Live c e (snd tb)
  Live (listing _ _ r g) e tb = Table-live e r (λ x m → Mount-live (g x) e m) tb

  Live-list [] _ _ = ⊤
  Live-list (t ∷ ts) e tb = Live t e (fst tb) × Live-list ts e (snd tb)

  Mount-live t e m =
    (Mounted.cached m ≡ cache-at cells t e) × (Mounted.recorded m ≡ reads-at cells t e) ×
    Live t e (Mounted.inner m)

  mount-live : ∀ {p} (t : Template Γ p) e n → Live t e (fst (mount t e n))
  mount-live-list : ∀ {p} (ts : Templates Γ p) e n → Live-list ts e (fst (mount-list ts e n))
  mount-item-live : ∀ {p} (t : Template Γ p) e n → Mount-live t e (fst (mount-item t e n))

  mount-live (static _) e n = tt
  mount-live (bind-text _) e n = tt
  mount-live (tag _ _ ts) e n = mount-live-list ts e n
  mount-live (void-tag _ _) e n = tt
  mount-live (branch _ a b) e n = mount-live a e n , mount-live b e (snd (mount a e n))
  mount-live (region _) e n = tt
  mount-live (boundary f c) e n = mount-live f e n , mount-live c e (snd (mount f e n))
  mount-live (listing key eq r g) e n =
    relist-live key eq r (λ x m → Mount-live (g x) e m) (λ x → mount-item (g x) e)
      (λ x k → mount-item-live (g x) e k) e [] n

  mount-live-list [] e n = tt
  mount-live-list (t ∷ ts) e n = mount-live t e n , mount-live-list ts e (snd (mount t e n))

  mount-item-live t e n = refl , refl , mount-live t e n

  -- A pass keeps every table consistent with the new cells. Each item that
  -- is swept stays consistent by glitch freedom of its own graph, and each
  -- item that is mounted is consistent from scratch.
  refresh-live : ∀ {p} (t : Template Γ p) {cm e e′} → Changes cm e e′ → ∀ tb n →
    Live t e tb → Live t e′ (Pass.made (refresh t cm e′ tb n))
  refresh-live-list : ∀ {p} (ts : Templates Γ p) {cm e e′} → Changes cm e e′ → ∀ tb n →
    Live-list ts e tb → Live-list ts e′ (Pass.made (refresh-list ts cm e′ tb n))
  refresh-item-live : ∀ {p} (t : Template Γ p) {cm e e′} → Changes cm e e′ → ∀ node m k →
    Mount-live t e m → Mount-live t e′ (Pass.made (refresh-item t cm e′ node m k))

  refresh-live (static _) ch tb n _ = tt
  refresh-live (bind-text _) ch tb n _ = tt
  refresh-live (tag _ _ ts) ch tb n live = refresh-live-list ts ch tb n live
  refresh-live (void-tag _ _) ch tb n _ = tt
  refresh-live (branch _ a b) {cm} {e} {e′} ch tb n (la , lb) =
    refresh-live a ch (fst tb) n la ,
    refresh-live b ch (snd tb) (Pass.free (refresh a cm e′ (fst tb) n)) lb
  refresh-live (region _) ch tb n _ = tt
  refresh-live (boundary f c) {cm} {e} {e′} ch tb n (lf , lc) =
    refresh-live f ch (fst tb) n lf ,
    refresh-live c ch (snd tb) (Pass.free (refresh f cm e′ (fst tb) n)) lc
  refresh-live (listing key eq r g) {cm} {e} {e′} ch tb n live =
    revisit-live key eq r (λ x m → Mount-live (g x) e m) (λ x m → Mount-live (g x) e′ m)
      (λ x → mount-item (g x) e′) (λ x node m k → refresh-item (g x) cm e′ node m k)
      (λ x k → mount-item-live (g x) e′ k)
      (λ x node m k l → refresh-item-live (g x) ch node m k l) ch tb n live

  refresh-live-list [] ch tb n _ = tt
  refresh-live-list (t ∷ ts) {cm} {e} {e′} ch tb n (l , ls) =
    refresh-live t ch (fst tb) n l ,
    refresh-live-list ts ch (snd tb) (Pass.free (refresh t cm e′ (fst tb) n)) ls

  refresh-item-live t {cm} {e} {e′} ch node m k (c≡ , d≡ , live) =
    fst (swept cells t e e′ c≡ d≡) , snd (swept cells t e e′ c≡ d≡) ,
    refresh-live t ch (Mounted.inner m) k live

------------------------------------------------------------------------
-- Precision and node identity of a list

  -- A list reruns its reader only if a cell it read last time changed:
  -- otherwise it keeps its list, its reads and its entries, and each item
  -- sweeps its own graph.
  list-quiet : ∀ {p q} {A K : Set} (key : ℕ → A → K) (eq : DecEq K)
    (r : Reader Γ (Avail p (List A))) (g : A → Template Γ q) {cm e e′} →
    Changes cm e e′ → ∀ tb n → Agree (Table.seen tb) e e′ →
    refresh (listing key eq r g) cm e′ tb n ≡
      sweep-table (λ x node m k → refresh-item (g x) cm e′ node m k) tb n
  list-quiet key eq r g {cm} {e} {e′} ch tb n same =
    quiet (meets cm (Table.seen tb)) (agree-quiet cm (Table.seen tb) ch same)
    where
    quiet : ∀ β → β ≡ false →
      revisit β key eq r (λ x → mount-item (g x) e′)
        (λ x node m k → refresh-item (g x) cm e′ node m k) e′ tb n ≡
      sweep-table (λ x node m k → refresh-item (g x) cm e′ node m k) tb n
    quiet false refl = refl

  -- A list that reruns its reader gives its items the entries `reconcile`
  -- gives for the new keys.
  list-reconciled : ∀ {p q} {A K : Set} (key : ℕ → A → K) (eq : DecEq K)
    (r : Reader Γ (Avail p (List A))) (g : A → Template Γ q) {cm} e tb n →
    meets cm (Table.seen tb) ≡ true →
    entries (Table.members (Pass.made (refresh (listing key eq r g) cm e tb n))) ≡
      reconcile eq (entries (Table.members tb)) (keys key 0 (elements p r e)) n
  list-reconciled key eq r g {cm} e tb n q = again (meets cm (Table.seen tb)) q
    where
    again : ∀ β → β ≡ true →
      entries (Table.members (Pass.made (revisit β key eq r (λ x → mount-item (g x) e)
        (λ x node m k → refresh-item (g x) cm e node m k) e tb n))) ≡
      reconcile eq (entries (Table.members tb)) (keys key 0 (elements _ r e)) n
    again true refl =
      relist-entries key eq r (λ x → mount-item (g x) e) e (entries (Table.members tb)) n

  -- A key that a list showed and still shows keeps its node, whether the
  -- list reran or not.
  list-keeps-nodes : ∀ {p q} {A K : Set} (key : ℕ → A → K) (eq : DecEq K)
    (r : Reader Γ (Avail p (List A))) (g : A → Template Γ q) cm e tb n {k m} →
    node-of eq k (entries (Table.members tb)) ≡ just m → k ∈ keys key 0 (elements p r e) →
    node-of eq k (entries (Table.members (Pass.made (refresh (listing key eq r g) cm e tb n)))) ≡
      just m
  list-keeps-nodes {p} key eq r g cm e tb n {k} {m} shown kept = decide (meets cm (Table.seen tb))
    where
    decide : ∀ β →
      node-of eq k (entries (Table.members (Pass.made (revisit β key eq r (λ x → mount-item (g x) e)
        (λ x node m k → refresh-item (g x) cm e node m k) e tb n)))) ≡ just m
    decide true =
      trans
        (cong (node-of eq k)
          (relist-entries key eq r (λ x → mount-item (g x) e) e (entries (Table.members tb)) n))
        (keeps-nodes eq (entries (Table.members tb)) (keys key 0 (elements p r e)) n shown kept)
    decide false =
      trans
        (cong (node-of eq k)
          (sweep-entries (λ x node m k → refresh-item (g x) cm e node m k) (Table.members tb) n))
        shown

  -- An item logs exactly the holes its sweep demanded: those whose
  -- recorded reads met the change mask (`sweep-quiet`).
  item-reruns : ∀ {p} (t : Template Γ p) cm e node m k →
    Pass.reran (refresh-item t cm e node m k) ≡
      rerun-of node (positions (demand (wiring cells t)
        (changed (sweep-mount cells t e (Mounted.cached m) (Mounted.recorded m)))
        (Mounted.recorded m))) ++
      Pass.reran (refresh t cm e (Mounted.inner m) k)
  item-reruns t cm e node m k =
    cong (λ l → rerun-of node l ++ Pass.reran (refresh t cm e (Mounted.inner m) k))
      (sweep-log cells t e (Mounted.cached m) (Mounted.recorded m))

------------------------------------------------------------------------
-- The compiled template renders what `ui.ssr` renders

  compiled : ∀ {p} {@0 ε k} {Δ} (v : View (Ref Γ) p ε k) (e : Env Γ) (tb : Tables (compile v)) →
    Live (compile v) e tb → (vs : Env Δ) →
    fill (compile v) tb (fill-env (compile v) e vs) ≡ render (view-at e v)
  compiled-children : ∀ {p} {@0 ε k} {Δ} (cs : Children (Ref Γ) p ε k) (e : Env Γ)
    (tb : Tables-list (compile-children cs)) → Live-list (compile-children cs) e tb →
    (vs : Env Δ) →
    fill-list (compile-children cs) tb (fill-env-list (compile-children cs) e vs) ≡
      children (children-at e cs)
  -- A mounted item shows the render of its view.
  item-output : ∀ {q} {@0 φ k} (v : View (Ref Γ) q φ k) (e : Env Γ)
    (m : Mounted (holes (compile v) Γ) (Tables (compile v))) → Mount-live (compile v) e m →
    fill (compile v) (Mounted.inner m) (Mounted.cached m) ≡ render (view-at e v)
  -- A list shows its items' outputs.
  listed-output : ∀ {p q} {@0 φ k} {A K : Set} (key : ℕ → A → K) (eq : DecEq K)
    (s : Reader Γ (Avail p (List A))) (f : A → View (Ref Γ) q φ k) (e : Env Γ)
    (tb : Tables (listing key eq s (λ x → compile (f x)))) →
    Live (listing key eq s (λ x → compile (f x))) e tb →
    fill-items (λ x m → fill (compile (f x)) (Mounted.inner m) (Mounted.cached m))
      (Table.members tb) ≡
      items (λ x → view-at e (f x)) (listed (status p (Table.list tb)))

  compiled (text s) e tb _ vs = refl
  compiled {p} (show s) e tb _ vs = cong (map-avail p text-node) (signal-read s e)
  compiled (element {p} {q} t ps _ cs) e tb live vs =
    cong (map-avail (p ⊔ q) (element-node (tag-name t)))
      (cong₂ (both p q)
        (trans
          (cong (fill-attributes (compile-props ps))
            (rest-fill-list (compile-children cs) e
              (fill-env-attributes (compile-props ps) e vs)))
          (compiled-props ps e vs))
        (compiled-children cs e tb live (fill-env-attributes (compile-props ps) e vs)))
  compiled (void t ps _) e tb _ vs =
    cong (map-avail _ (void-node (tag-name t))) (compiled-props ps e vs)
  compiled (switch {p} {q} {r} c a b) e tb (la , lb) vs =
    trans
      (cong (λ x → map-avail (p ⊔ (q ⊔ r)) second
          (both p (q ⊔ r) x (fill-pick ca cb (fst tb) (snd tb) W (status p x))))
        (trans cond (signal-read c e)))
      (cong (λ z → map-avail (p ⊔ (q ⊔ r)) second (both p (q ⊔ r) (current (signal-at e c)) z))
        (picked (status p (current (signal-at e c)))))
    where
    C = result (signal-reader c) e
    ca = compile a
    cb = compile b
    W = fill-env cb e (fill-env ca e (C , vs))
    -- The branches' holes sit above the condition's.
    below-b : rest cb W ≡ fill-env ca e (C , vs)
    below-b = rest-fill cb e (fill-env ca e (C , vs))
    cond : condition ca cb W ≡ C
    cond = cong top (trans (cong (rest ca) below-b) (rest-fill ca e (C , vs)))
    branch-at : ∀ β →
      fill-branch ca cb (fst tb) (snd tb) W β ≡ choose β (view-at e a) (view-at e b)
    branch-at true =
      cong (widen-left q r)
        (trans (cong (fill ca (fst tb)) below-b) (compiled a e (fst tb) la (C , vs)))
    branch-at false =
      cong (widen-right q r) (compiled b e (snd tb) lb (fill-env ca e (C , vs)))
    picked : ∀ s → fill-pick ca cb (fst tb) (snd tb) W s ≡ pick (view-at e a) (view-at e b) s
    picked (value β) = branch-at β
    picked waiting = branch-at true
    picked (failed _) = branch-at true
  compiled (each {p} {q} s f) e tb live vs =
    trans
      (cong (λ y → map-avail (p ⊔ q) second (both p q (Table.list tb) y))
        (listed-output (λ i _ → i) _≟ℕ_ (signal-reader s) f e tb live))
      (cong (λ x → map-avail (p ⊔ q) second
          (both p q x (items (λ a → view-at e (f a)) (listed (status p x)))))
        (trans (sym (cong fst (fst live))) (signal-read s e)))
  compiled (suspense f c) e tb (lf , lc) vs =
    trans
      (cong₂ (fill-settle {Γ}) (compiled c e (snd tb) lc (fill-env (compile f) e vs))
        (trans
          (cong (fill (compile f) (fst tb)) (rest-fill (compile c) e (fill-env (compile f) e vs)))
          (compiled f e (fst tb) lf vs)))
      (settled (render (view-at e c)))
    where
    settled : ∀ s → fill-settle {Γ} s (render (view-at e f)) ≡ settle (view-at e f) s
    settled (value ns) = refl
    settled waiting = refl
    settled (failed _) = refl
  compiled (catch _ c) e tb live vs = compiled c e tb live vs
  compiled (island c) e tb _ vs = refl
  compiled (nested c) e tb _ vs = drawn-setup c e
  compiled (for {p} {q} eq key s f) e tb live vs =
    trans
      (cong (λ y → map-avail (p ⊔ q) second (both p q (Table.list tb) y))
        (listed-output (λ _ x → key x) eq (signal-reader s) f e tb live))
      (cong (λ x → map-avail (p ⊔ q) second
          (both p q x (items (λ a → view-at e (f a)) (listed (status p x)))))
        (trans (sym (cong fst (fst live))) (signal-read s e)))

  compiled-children [] e tb _ vs = refl
  compiled-children (_∷_ {p} {q} v cs) e tb (lv , ls) vs =
    cong (map-avail (p ⊔ q) concatenate)
      (cong₂ (both p q)
        (trans
          (cong (fill (compile v) (fst tb))
            (rest-fill-list (compile-children cs) e (fill-env (compile v) e vs)))
          (compiled v e (fst tb) lv vs))
        (compiled-children cs e (snd tb) ls (fill-env (compile v) e vs)))

  item-output v e m (c≡ , _ , live) =
    trans (cong (fill (compile v) (Mounted.inner m)) (trans c≡ (cache-fill cells (compile v) e)))
      (compiled v e (Mounted.inner m) live e)

  listed-output {p} key eq s f e tb (_ , live) =
    filled-items (λ x → view-at e (f x))
      (λ x m → fill (compile (f x)) (Mounted.inner m) (Mounted.cached m))
      (λ x m → Mount-live (compile (f x)) e m) (λ x m l → item-output (f x) e m l)
      (listed (status p (Table.list tb))) (Table.members tb) live
