{-# OPTIONS --safe --without-K --erasure #-}

module ui.compile_graph (Backend : Set) where

open import prelude.bool using (true; false)
open import prelude.equality using (_≡_; refl; sym; trans; cong)
open import prelude.list using ([]; _∷_)
open import prelude.logic using (tt; ⊥-elim; _×_; _,_)
open import prelude.maybe using (just)
open import signals.graph using
  ( Ctx; _∋_; there; Env; lookup; Mask; Changes; bit; unchanged-node; changed-node
  ; positions; differs; flag-differs
  )
open import signals.dynamic using
  ( Reader; give; read; consult; Same; Agree; Graph; ∅; signal; computed; Sources; eval
  ; Patch; apply; propagate; values; changed; deps; log; Step; sweep; Agrees; Reads
  ; track; demand; log-demand; reads-of; not-demanded; meets; meets-false; meets-clear
  )
  renaming (value to result)
open import ui.availability using (Availability)
open import ui.compile_readers Backend using (Cells; []; _∷_)
open import ui.compile_templates Backend using
  ( Bind; at; Template; Attributes; Templates; static; bind-text; tag; void-tag; branch
  ; region; boundary; listing; []; bind-attribute; _∷_; holes; holes-attributes
  ; holes-list; fill-env; fill-env-attributes; fill-env-list
  )

------------------------------------------------------------------------
-- The graph

-- A context with the cells at its bottom.
data Above (Γ : Ctx) : Ctx → Set₁ where
  base : Above Γ Γ
  up : ∀ {X Δ} → Above Γ Δ → Above Γ (X ∷ Δ)

below : ∀ {Γ Δ} → Above Γ Δ → Env Δ → Env Γ
below base vs = vs
below (up a) (_ , vs) = below a vs

raise : ∀ {Γ Δ A} → Above Γ Δ → Γ ∋ A → Δ ∋ A
raise base x = x
raise (up a) x = there (raise a x)

lookup-raise : ∀ {Γ Δ A} (a : Above Γ Δ) (x : Γ ∋ A) (vs : Env Δ) →
  lookup vs (raise a x) ≡ lookup (below a vs) x
lookup-raise base x vs = refl
lookup-raise (up a) x (_ , vs) = lookup-raise a x vs

-- A reader of the cells, read from above: it marks the same cells and
-- reads them through `below`.
pad : ∀ {Γ Δ} → Above Γ Δ → Mask Γ → Mask Δ
pad base m = m
pad (up a) m = false , pad a m

same-below : ∀ {Γ Δ} (a : Above Γ Δ) (m : Mask Γ) {old new : Env Δ} →
  Same (pad a m) old new → Same m (below a old) (below a new)
same-below base m s = s
same-below (up a) m {_ , _} {_ , _} (_ , s) = same-below a m s

lift-reader : ∀ {Γ Δ A} → Above Γ Δ → Reader Γ A → Reader Δ A
lift-reader a (give x) = give x
lift-reader a (read x k) = read (raise a x) (λ v → lift-reader a (k v))
lift-reader a (consult m g l k) =
  consult (pad a m) (λ vs → g (below a vs)) (λ s → l (same-below a m s))
    (λ v → lift-reader a (k v))

result-lift : ∀ {Γ Δ A} (a : Above Γ Δ) (r : Reader Γ A) (vs : Env Δ) →
  result (lift-reader a r) vs ≡ result r (below a vs)
result-lift a (give x) vs = refl
result-lift a (read x k) vs =
  trans (cong (λ v → result (lift-reader a (k v)) vs) (lookup-raise a x vs))
    (result-lift a (k (lookup (below a vs) x)) vs)
result-lift a (consult m g l k) vs = result-lift a (k (g (below a vs))) vs

-- The store: one source signal per cell.
store : ∀ {Γ} → Cells Γ → Graph Γ
store [] = ∅
store (e ∷ cs) = signal (store cs) e

sources : ∀ {Γ} (cs : Cells Γ) → Env Γ → Sources (store cs)
sources [] _ = tt
sources (_ ∷ cs) (v , vs) = v , sources cs vs

eval-store : ∀ {Γ} (cs : Cells Γ) (vs : Env Γ) → eval (store cs) (sources cs vs) ≡ vs
eval-store [] tt = refl
eval-store (_ ∷ cs) (v , vs) = cong (v ,_) (eval-store cs vs)

-- A batch that writes every cell. The sweep compares each written value
-- with the cached one, so an unchanged cell stays quiet.
write-all : ∀ {Γ} (cs : Cells Γ) → Env Γ → Patch (store cs)
write-all [] _ = tt
write-all (_ ∷ cs) (v , vs) = just v , write-all cs vs

apply-all : ∀ {Γ} (cs : Cells Γ) (vs : Env Γ) (s : Sources (store cs)) →
  apply (store cs) (write-all cs vs) s ≡ sources cs vs
apply-all [] _ _ = refl
apply-all (_ ∷ cs) (v , vs) (_ , s) = cong (v ,_) (apply-all cs vs s)

module _ {Γ : Ctx} where

  -- One computed node per hole, whose reader reads the cells it needs.
  wire : ∀ {p Δ} (t : Template Γ p) → Graph Δ → Above Γ Δ → Graph (holes t Δ)
  wire-attributes : ∀ {p Δ} (as : Attributes Γ p) → Graph Δ → Above Γ Δ →
    Graph (holes-attributes as Δ)
  wire-list : ∀ {p Δ} (ts : Templates Γ p) → Graph Δ → Above Γ Δ →
    Graph (holes-list ts Δ)
  lift : ∀ {p Δ} (t : Template Γ p) → Above Γ Δ → Above Γ (holes t Δ)
  lift-attributes : ∀ {p Δ} (as : Attributes Γ p) → Above Γ Δ →
    Above Γ (holes-attributes as Δ)
  lift-list : ∀ {p Δ} (ts : Templates Γ p) → Above Γ Δ → Above Γ (holes-list ts Δ)

  wire (static _) G a = G
  wire (bind-text b) G a = computed G (Bind.eq b) (lift-reader a (Bind.reader b))
  wire (tag _ as ts) G a = wire-list ts (wire-attributes as G a) (lift-attributes as a)
  wire (void-tag _ as) G a = wire-attributes as G a
  wire (branch c x y) G a =
    wire y (wire x (computed G (Bind.eq c) (lift-reader a (Bind.reader c))) (up a)) (lift x (up a))
  wire (region b) G a = computed G (Bind.eq b) (lift-reader a (Bind.reader b))
  wire (boundary f c) G a = wire c (wire f G a) (lift f a)
  wire (listing _ _ _ _) G a = G

  wire-attributes [] G a = G
  wire-attributes (bind-attribute _ b as) G a =
    wire-attributes as (computed G (Bind.eq b) (lift-reader a (Bind.reader b))) (up a)

  wire-list [] G a = G
  wire-list (t ∷ ts) G a = wire-list ts (wire t G a) (lift t a)

  lift (static _) a = a
  lift (bind-text _) a = up a
  lift (tag _ as ts) a = lift-list ts (lift-attributes as a)
  lift (void-tag _ as) a = lift-attributes as a
  lift (branch _ x y) a = lift y (lift x (up a))
  lift (region _) a = up a
  lift (boundary f c) a = lift c (lift f a)
  lift (listing _ _ _ _) a = a

  lift-attributes [] a = a
  lift-attributes (bind-attribute _ _ as) a = lift-attributes as (up a)

  lift-list [] a = a
  lift-list (t ∷ ts) a = lift-list ts (lift t a)

  -- Computed nodes add no source, so the sources and batches of the graph
  -- are those of the store below it.
  src : ∀ {p Δ} (t : Template Γ p) {G : Graph Δ} (a : Above Γ Δ) → Sources G →
    Sources (wire t G a)
  src-attributes : ∀ {p Δ} (as : Attributes Γ p) {G : Graph Δ} (a : Above Γ Δ) →
    Sources G → Sources (wire-attributes as G a)
  src-list : ∀ {p Δ} (ts : Templates Γ p) {G : Graph Δ} (a : Above Γ Δ) →
    Sources G → Sources (wire-list ts G a)

  src (static _) a s = s
  src (bind-text _) a s = s
  src (tag _ as ts) a s = src-list ts (lift-attributes as a) (src-attributes as a s)
  src (void-tag _ as) a s = src-attributes as a s
  src (branch _ x y) a s = src y (lift x (up a)) (src x (up a) s)
  src (region _) a s = s
  src (boundary f c) a s = src c (lift f a) (src f a s)
  src (listing _ _ _ _) a s = s

  src-attributes [] a s = s
  src-attributes (bind-attribute _ _ as) a s = src-attributes as (up a) s

  src-list [] a s = s
  src-list (t ∷ ts) a s = src-list ts (lift t a) (src t a s)

  batch : ∀ {p Δ} (t : Template Γ p) {G : Graph Δ} (a : Above Γ Δ) → Patch G →
    Patch (wire t G a)
  batch-attributes : ∀ {p Δ} (as : Attributes Γ p) {G : Graph Δ} (a : Above Γ Δ) →
    Patch G → Patch (wire-attributes as G a)
  batch-list : ∀ {p Δ} (ts : Templates Γ p) {G : Graph Δ} (a : Above Γ Δ) →
    Patch G → Patch (wire-list ts G a)

  batch (static _) a q = q
  batch (bind-text _) a q = q
  batch (tag _ as ts) a q = batch-list ts (lift-attributes as a) (batch-attributes as a q)
  batch (void-tag _ as) a q = batch-attributes as a q
  batch (branch _ x y) a q = batch y (lift x (up a)) (batch x (up a) q)
  batch (region _) a q = q
  batch (boundary f c) a q = batch c (lift f a) (batch f a q)
  batch (listing _ _ _ _) a q = q

  batch-attributes [] a q = q
  batch-attributes (bind-attribute _ _ as) a q = batch-attributes as (up a) q

  batch-list [] a q = q
  batch-list (t ∷ ts) a q = batch-list ts (lift t a) (batch t a q)

  apply-batch : ∀ {p Δ} (t : Template Γ p) {G : Graph Δ} (a : Above Γ Δ)
    (q : Patch G) (s : Sources G) →
    apply (wire t G a) (batch t a q) (src t a s) ≡ src t a (apply G q s)
  apply-batch-attributes : ∀ {p Δ} (as : Attributes Γ p) {G : Graph Δ}
    (a : Above Γ Δ) (q : Patch G) (s : Sources G) →
    apply (wire-attributes as G a) (batch-attributes as a q) (src-attributes as a s) ≡
      src-attributes as a (apply G q s)
  apply-batch-list : ∀ {p Δ} (ts : Templates Γ p) {G : Graph Δ} (a : Above Γ Δ)
    (q : Patch G) (s : Sources G) →
    apply (wire-list ts G a) (batch-list ts a q) (src-list ts a s) ≡
      src-list ts a (apply G q s)

  apply-batch (static _) a q s = refl
  apply-batch (bind-text _) a q s = refl
  apply-batch (tag _ as ts) a q s =
    trans (apply-batch-list ts (lift-attributes as a) (batch-attributes as a q)
        (src-attributes as a s))
      (cong (src-list ts (lift-attributes as a)) (apply-batch-attributes as a q s))
  apply-batch (void-tag _ as) a q s = apply-batch-attributes as a q s
  apply-batch (branch _ x y) a q s =
    trans (apply-batch y (lift x (up a)) (batch x (up a) q) (src x (up a) s))
      (cong (src y (lift x (up a))) (apply-batch x (up a) q s))
  apply-batch (region _) a q s = refl
  apply-batch (boundary f c) a q s =
    trans (apply-batch c (lift f a) (batch f a q) (src f a s))
      (cong (src c (lift f a)) (apply-batch f a q s))
  apply-batch (listing _ _ _ _) a q s = refl

  apply-batch-attributes [] a q s = refl
  apply-batch-attributes (bind-attribute _ _ as) a q s = apply-batch-attributes as (up a) q s

  apply-batch-list [] a q s = refl
  apply-batch-list (t ∷ ts) a q s =
    trans (apply-batch-list ts (lift t a) (batch t a q) (src t a s))
      (cong (src-list ts (lift t a)) (apply-batch t a q s))

  -- The holes above the cells.
  below-lift : ∀ {p Δ} (t : Template Γ p) (a : Above Γ Δ) (e : Env Γ) (vs : Env Δ) →
    below (lift t a) (fill-env t e vs) ≡ below a vs
  below-lift-attributes : ∀ {p Δ} (as : Attributes Γ p) (a : Above Γ Δ) (e : Env Γ)
    (vs : Env Δ) → below (lift-attributes as a) (fill-env-attributes as e vs) ≡ below a vs
  below-lift-list : ∀ {p Δ} (ts : Templates Γ p) (a : Above Γ Δ) (e : Env Γ)
    (vs : Env Δ) → below (lift-list ts a) (fill-env-list ts e vs) ≡ below a vs

  below-lift (static _) a e vs = refl
  below-lift (bind-text _) a e vs = refl
  below-lift (tag _ as ts) a e vs =
    trans (below-lift-list ts (lift-attributes as a) e (fill-env-attributes as e vs))
      (below-lift-attributes as a e vs)
  below-lift (void-tag _ as) a e vs = below-lift-attributes as a e vs
  below-lift (branch c x y) a e vs =
    trans (below-lift y (lift x (up a)) e (fill-env x e (at c e , vs)))
      (below-lift x (up a) e (at c e , vs))
  below-lift (region _) a e vs = refl
  below-lift (boundary f c) a e vs =
    trans (below-lift c (lift f a) e (fill-env f e vs)) (below-lift f a e vs)
  below-lift (listing _ _ _ _) a e vs = refl

  below-lift-attributes [] a e vs = refl
  below-lift-attributes (bind-attribute _ b as) a e vs =
    below-lift-attributes as (up a) e (at b e , vs)

  below-lift-list [] a e vs = refl
  below-lift-list (t ∷ ts) a e vs =
    trans (below-lift-list ts (lift t a) e (fill-env t e vs)) (below-lift t a e vs)

  -- Evaluating the graph from scratch fills every hole from the cells.
  eval-wire : ∀ {p Δ} (t : Template Γ p) (G : Graph Δ) (a : Above Γ Δ) (s : Sources G) →
    eval (wire t G a) (src t a s) ≡ fill-env t (below a (eval G s)) (eval G s)
  eval-wire-attributes : ∀ {p Δ} (as : Attributes Γ p) (G : Graph Δ) (a : Above Γ Δ)
    (s : Sources G) →
    eval (wire-attributes as G a) (src-attributes as a s) ≡
      fill-env-attributes as (below a (eval G s)) (eval G s)
  eval-wire-list : ∀ {p Δ} (ts : Templates Γ p) (G : Graph Δ) (a : Above Γ Δ)
    (s : Sources G) →
    eval (wire-list ts G a) (src-list ts a s) ≡
      fill-env-list ts (below a (eval G s)) (eval G s)
  -- A hole's node reads exactly the cells.
  node : ∀ {X Δ} (b : Bind Γ X) (G : Graph Δ) (a : Above Γ Δ) (s : Sources G) →
    eval (computed G (Bind.eq b) (lift-reader a (Bind.reader b))) s ≡
      (at b (below a (eval G s)) , eval G s)
  node b G a s = cong (_, eval G s) (result-lift a (Bind.reader b) (eval G s))

  eval-wire (static _) G a s = refl
  eval-wire (bind-text b) G a s = node b G a s
  eval-wire (tag _ as ts) G a s =
    trans (eval-wire-list ts (wire-attributes as G a) (lift-attributes as a)
        (src-attributes as a s))
      (trans (cong (λ ws → fill-env-list ts (below (lift-attributes as a) ws) ws)
          (eval-wire-attributes as G a s))
        (cong (λ e → fill-env-list ts e
            (fill-env-attributes as (below a (eval G s)) (eval G s)))
          (below-lift-attributes as a (below a (eval G s)) (eval G s))))
  eval-wire (void-tag _ as) G a s = eval-wire-attributes as G a s
  eval-wire (branch c x y) G a s =
    trans (eval-wire y (wire x G′ (up a)) (lift x (up a)) (src x (up a) s))
      (trans (cong (λ ws → fill-env y (below (lift x (up a)) ws) ws)
          (trans (eval-wire x G′ (up a) s) (cong (λ ws → fill-env x (below (up a) ws) ws)
            (node c G a s))))
        (cong (λ e → fill-env y e (fill-env x (below a (eval G s)) (at c (below a (eval G s)) , eval G s)))
          (below-lift x (up a) (below a (eval G s)) (at c (below a (eval G s)) , eval G s))))
    where
    G′ = computed G (Bind.eq c) (lift-reader a (Bind.reader c))
  eval-wire (region b) G a s = node b G a s
  eval-wire (boundary f c) G a s =
    trans (eval-wire c (wire f G a) (lift f a) (src f a s))
      (trans (cong (λ ws → fill-env c (below (lift f a) ws) ws) (eval-wire f G a s))
        (cong (λ e → fill-env c e (fill-env f (below a (eval G s)) (eval G s)))
          (below-lift f a (below a (eval G s)) (eval G s))))
  eval-wire (listing _ _ _ _) G a s = refl

  eval-wire-attributes [] G a s = refl
  eval-wire-attributes (bind-attribute _ b as) G a s =
    trans (eval-wire-attributes as (computed G (Bind.eq b) (lift-reader a (Bind.reader b))) (up a) s)
      (cong (λ ws → fill-env-attributes as (below (up a) ws) ws) (node b G a s))

  eval-wire-list [] G a s = refl
  eval-wire-list (t ∷ ts) G a s =
    trans (eval-wire-list ts (wire t G a) (lift t a) (src t a s))
      (trans (cong (λ ws → fill-env-list ts (below (lift t a) ws) ws) (eval-wire t G a s))
        (cong (λ e → fill-env-list ts e (fill-env t (below a (eval G s)) (eval G s)))
          (below-lift t a (below a (eval G s)) (eval G s))))

------------------------------------------------------------------------
-- A template's graph over the cells

module _ {Γ : Ctx} (cs : Cells Γ) {p : Availability} (t : Template Γ p) where

  wiring : Graph (holes t Γ)
  wiring = wire t (store cs) base

  -- The values and the reads of the graph evaluated from scratch.
  cache-at : Env Γ → Env (holes t Γ)
  cache-at vs = eval wiring (src t base (sources cs vs))

  reads-at : Env Γ → Reads (holes t Γ)
  reads-at vs = track wiring (src t base (sources cs vs))

  -- One sweep of the graph once the cells hold `vs`, from the values `c`
  -- and the reads `d` of the last one.
  sweep-mount : Env Γ → Env (holes t Γ) → Reads (holes t Γ) → Step (holes t Γ)
  sweep-mount vs c d = propagate wiring (batch t base (write-all cs vs)) c d

  -- Evaluated from scratch, the graph holds the template's holes filled
  -- from the cells.
  cache-fill : ∀ vs → cache-at vs ≡ fill-env t vs vs
  cache-fill vs =
    trans (eval-wire t (store cs) base (sources cs vs))
      (cong (λ ws → fill-env t ws ws) (eval-store cs vs))

  -- Glitch freedom of the sweep: a graph consistent with the cells `vs` is
  -- consistent with `vs′` after one sweep.
  swept : ∀ vs vs′ {c d} → c ≡ cache-at vs → d ≡ reads-at vs →
    (values (sweep-mount vs′ c d) ≡ cache-at vs′) ×
    (deps (sweep-mount vs′ c d) ≡ reads-at vs′)
  swept vs vs′ refl refl =
    trans (Agrees.consistent (sweep wiring S P)) (cong (eval wiring) new-sources) ,
    trans (Agrees.tracked (sweep wiring S P)) (cong (track wiring) new-sources)
    where
    S = src t base (sources cs vs)
    P = batch t base (write-all cs vs′)
    new-sources : apply wiring P S ≡ src t base (sources cs vs′)
    new-sources =
      trans (apply-batch t base (write-all cs vs′) (sources cs vs))
        (cong (src t base) (apply-all cs vs′ (sources cs vs)))

  -- The change mask of the sweep is exact.
  swept-exact : ∀ vs vs′ {c d} → c ≡ cache-at vs → d ≡ reads-at vs →
    Changes (changed (sweep-mount vs′ c d)) c (values (sweep-mount vs′ c d))
  swept-exact vs vs′ refl refl =
    Agrees.exact (sweep wiring (src t base (sources cs vs)) (batch t base (write-all cs vs′)))

  -- A sweep reruns exactly the holes whose recorded reads meet the change
  -- mask: its log lists the positions `demand` selects ...
  sweep-log : ∀ vs c d →
    log (sweep-mount vs c d) ≡ positions (demand wiring (changed (sweep-mount vs c d)) d)
  sweep-log vs c d = log-demand wiring (batch t base (write-all cs vs)) c d

  -- ... and a hole none of whose last reads changed is not among them.
  sweep-quiet : ∀ vs vs′ {c d} → c ≡ cache-at vs → d ≡ reads-at vs →
    ∀ {X} (x : holes t Γ ∋ X) → Agree (reads-of d x) c (values (sweep-mount vs′ c d)) →
    bit (demand wiring (changed (sweep-mount vs′ c d)) d) x ≡ false
  sweep-quiet vs vs′ c≡ d≡ x same = not-demanded wiring _ _ x (swept-exact vs vs′ c≡ d≡) same

-- The cells whose values differ.
cell-changes : ∀ {Γ} → Cells Γ → Env Γ → Env Γ → Mask Γ
cell-changes [] _ _ = tt
cell-changes (eq ∷ cs) (v , vs) (w , ws) = differs (eq v w) , cell-changes cs vs ws

cell-changes-exact : ∀ {Γ} (cs : Cells Γ) old new → Changes (cell-changes cs old new) old new
cell-changes-exact [] _ _ = tt
cell-changes-exact (eq ∷ cs) (v , vs) (w , ws) = flag-differs (eq v w) , cell-changes-exact cs vs ws

-- A mask that meets no changed cell marks only cells that kept their
-- values, and conversely.
quiet-agree : ∀ {Γ} (cm m : Mask Γ) {e e′ : Env Γ} → Changes cm e e′ →
  meets cm m ≡ false → Agree m e e′
quiet-agree cm m ch q x b = unchanged-node x ch (meets-false cm m x q b)

agree-quiet : ∀ {Γ} (cm m : Mask Γ) {e e′ : Env Γ} → Changes cm e e′ → Agree m e e′ →
  meets cm m ≡ false
agree-quiet cm m ch ag = meets-clear cm m clear
  where
  clear : ∀ {B} (x : _ ∋ B) → bit m x ≡ true → bit cm x ≡ false
  clear x b = decide (bit cm x) refl
    where
    decide : ∀ β → bit cm x ≡ β → bit cm x ≡ false
    decide false q = q
    decide true q = ⊥-elim (changed-node x ch q (sym (ag x b)))

agree-along : ∀ {Γ} {m n : Mask Γ} {e e′ : Env Γ} → m ≡ n → Agree n e e′ →
  Agree m e e′
agree-along refl ag = ag
