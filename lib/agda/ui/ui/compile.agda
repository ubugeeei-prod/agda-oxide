{-# OPTIONS --safe --without-K --erasure #-}

-- Compile a `ui.core` view to a signal graph and a template, after Vue
-- Vapor and Solid: the static parts of the view become a template, and
-- every place that reads a signal becomes a hole that a computed node of
-- the graph fills.
--
-- The view's cells are the source signals of a `signals.dynamic` graph.
-- Each hole is a computed node whose reader reads exactly the cells the
-- first render reads for that place: the text of a `show`, the encoded
-- value of an attribute, the condition of a `switch`, or the whole output
-- of a nested component. An action writes the cells; one sweep then reruns
-- only the holes that read a cell that changed, and the template filled
-- from the holes is the DOM.
--
-- A list or a keyed list is a `listing`. Its items are not holes of the
-- graph: the runtime keeps a table beside it, with the list its reader
-- last read, the cells that reader read, and one mounted item per element.
-- Each item has a key, a DOM node and its own compiled template, graph and
-- tables over the same cells. An action reruns the list's reader only if a
-- cell it read changed (`list-quiet`), and then reconciles the items by key
-- (`list-reconciled`), so a key that stays keeps its node
-- (`list-keeps-nodes`). Otherwise every item sweeps its own graph and
-- reruns only the holes whose reads changed (`item-reruns`).
--
-- `start-agrees` shows that the compiled output first equals `ui.ssr`'s
-- render of the view, and `trace-agrees` that it equals that render of the
-- current cells after every action of any trace. A hole none of whose
-- reads changed is not rerun (`hole-not-rerun`), and one whose change bit
-- is clear keeps its fragment (`hole-kept`): a backend patches only the
-- holes whose bits are set.
module ui.compile (Backend : Set) where

open import prelude.bool using (false)
open import prelude.equality using (_≡_; refl; trans; cong)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; _×_; _,_; fst; snd)
open import prelude.nat using (ℕ)
open import signals.graph using
  ( Ctx; _∋_; Env; lookup; Changes; bit; unchanged-node; positions
  )
open import signals.dynamic using
  ( Agree; eval; values; changed; deps; log; Step; Reads; track; demand; reads-of
  )
open import ui.availability using (Availability)
open import ui.dom using (Node)
open import ui.core Backend using (View; Action)
open import ui.ssr_render Backend using (Avail; render; Host)
open import ui.compile_readers Backend public using
  ( Cells; []; _∷_; Ref; reference; assign; same-mark; ref; fixed; signal-at; props-at
  ; view-at; setup-at; children-at; run; replay; signal-reader; props-reader; draw
  ; draw-setup; draw-children; draw-items; draw-choose; draw-pick; draw-settle; then
  ; then₂; signal-read; props-read; drawn; drawn-setup; drawn-children; drawn-items
  ; drawn-choose; drawn-pick; drawn-settle
  )
open import ui.compile_templates Backend public using
  ( top; pop; Bind; bind; at; Template; Attributes; Templates; static; bind-text; tag
  ; void-tag; branch; region; boundary; listing; []; bind-attribute; _∷_; Item; item
  ; Table; table; Mounted; mounted; fill-items; name-eq; fault-eq; status-eq; avail-eq
  ; bool-eq; list-eq; maybe-eq; compile; compile-props; compile-children; holes
  ; holes-attributes; holes-list; fill-env; fill-env-attributes; fill-env-list; rest
  ; rest-attributes; rest-list; Tables; Tables-list; fill; fill-attributes; fill-list
  ; fill-branch; fill-pick; condition; fill-settle; rest-fill; rest-fill-attributes
  ; rest-fill-list; head-fill; compiled-props
  )
open import ui.compile_graph Backend public using
  ( Above; base; up; below; raise; lookup-raise; pad; same-below; lift-reader
  ; result-lift; store; sources; eval-store; write-all; apply-all; wire; wire-attributes
  ; wire-list; lift; lift-attributes; lift-list; src; src-attributes; src-list; batch
  ; batch-attributes; batch-list; apply-batch; apply-batch-attributes; apply-batch-list
  ; below-lift; below-lift-attributes; below-lift-list; eval-wire; eval-wire-attributes
  ; eval-wire-list; node; wiring; cache-at; reads-at; sweep-mount; cache-fill; swept
  ; swept-exact; sweep-log; sweep-quiet; cell-changes; cell-changes-exact; quiet-agree
  ; agree-quiet; agree-along
  )
open import ui.compile_lists Backend public using
  ( Rerun; relisted; item-reran; rerun-of; Pass; pass; pass-pair; mount-pair; keys
  ; elements; entries; place; relist; cons-item; sweep-items; sweep-table; revisit
  ; Items-live; Table-live; drop-suc; keys-length; reconcile-length; place-live
  ; place-entries; relist-live; relist-entries; sweep-live; sweep-entries; revisit-live
  ; filled-items; mount; mount-list; mount-item; refresh; refresh-list; refresh-item
  ; Live; Live-list; Mount-live; mount-live; mount-live-list; mount-item-live
  ; refresh-live; refresh-live-list; refresh-item-live; list-quiet; list-reconciled
  ; list-keeps-nodes; item-reruns; compiled; compiled-children; item-output
  ; listed-output
  )

------------------------------------------------------------------------
-- The compiled runtime

module _ {Γ : Ctx} (cs : Cells Γ) {p : Availability} (t : Template Γ p) where

  record State : Set where
    constructor state
    field
      -- The written values of the cells.
      written : Env Γ
      -- The value of every node of the graph.
      cache : Env (holes t Γ)
      -- What each hole read in its last evaluation.
      reads : Reads (holes t Γ)
      -- The tables of the template's lists.
      tables : Tables t
      -- The next unused DOM node of a list item.
      unused : ℕ

  open State public using (written; cache; reads; tables)

  start : Env Γ → State
  start vs =
    state vs (cache-at cs t vs) (reads-at cs t vs) (fst (mount cs t vs 0)) (snd (mount cs t vs 0))

  -- The batch of an action: every cell gets its new value.
  sweep-after : Env Γ → State → Step (holes t Γ)
  sweep-after vs st = sweep-mount cs t vs (cache st) (reads st)

  -- The pass over the lists once the cells hold `vs`.
  refresh-after : Env Γ → State → Pass (Tables t)
  refresh-after vs st = refresh cs t (cell-changes cs (written st) vs) vs (tables st) (State.unused st)

  -- Run an action on the cells, then sweep the change through the graph
  -- once and refresh the lists. Only the holes that read a changed cell
  -- rerun.
  act : Host → Action (Ref Γ) ⊤ → State → State
  act h a st =
    state (run h a (written st)) (values (sweep-after (run h a (written st)) st))
      (deps (sweep-after (run h a (written st)) st))
      (Pass.made (refresh-after (run h a (written st)) st))
      (Pass.free (refresh-after (run h a (written st)) st))

  -- What an action reran inside the lists.
  reruns : Host → Action (Ref Γ) ⊤ → State → List Rerun
  reruns h a st = Pass.reran (refresh-after (run h a (written st)) st)

  play : Host → List (Action (Ref Γ) ⊤) → State → State
  play h [] st = st
  play h (a ∷ as) st = play h as (act h a st)

  -- What the DOM shows: the template filled from the holes and the lists'
  -- items.
  output : State → Avail p (List Node)
  output st = fill t (tables st) (cache st)

  -- The cache is the graph evaluated from scratch on the written cells, the
  -- reads are those of that evaluation, and every table agrees with them.
  Consistent : State → Set
  Consistent st =
    (cache st ≡ eval (wiring cs t) (src t base (sources cs (written st)))) ×
    (reads st ≡ track (wiring cs t) (src t base (sources cs (written st)))) ×
    Live cs t (written st) (tables st)

  start-consistent : ∀ vs → Consistent (start vs)
  start-consistent vs = refl , refl , mount-live cs t vs 0

  -- Glitch freedom of the sweep keeps the cache and the reads consistent,
  -- and the pass over the lists keeps every table consistent.
  act-consistent : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st → Consistent (act h a st)
  act-consistent h a (state vs c d tb n) (c≡ , d≡ , live) =
    fst (swept cs t vs (run h a vs) c≡ d≡) , snd (swept cs t vs (run h a vs) c≡ d≡) ,
    refresh-live cs t (cell-changes-exact cs vs (run h a vs)) tb n live

  -- After an action, a hole whose change bit is clear keeps its value, and
  -- one whose bit is set changed.
  act-exact : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st →
    Changes (changed (sweep-after (run h a (written st)) st)) (cache st)
      (values (sweep-after (run h a (written st)) st))
  act-exact h a st (c≡ , d≡ , _) = swept-exact cs t (written st) (run h a (written st)) c≡ d≡

  hole-kept : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st → ∀ {X} (x : holes t Γ ∋ X) →
    bit (changed (sweep-after (run h a (written st)) st)) x ≡ false →
    lookup (cache (act h a st)) x ≡ lookup (cache st) x
  hole-kept h a st ok x clear = unchanged-node x (act-exact h a st ok) clear

  -- An action reruns exactly the holes whose last reads changed: the
  -- sweep's log lists the positions `demand` selects ...
  act-log : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st →
    log (sweep-after (run h a (written st)) st) ≡
      positions (demand (wiring cs t) (changed (sweep-after (run h a (written st)) st)) (reads st))
  act-log h a st = sweep-log cs t (run h a (written st)) (cache st) (reads st)

  -- ... and a hole none of whose last reads changed is not among them.
  hole-not-rerun : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st →
    ∀ {X} (x : holes t Γ ∋ X) → Agree (reads-of (reads st) x) (cache st) (cache (act h a st)) →
    bit (demand (wiring cs t) (changed (sweep-after (run h a (written st)) st)) (reads st)) x ≡ false
  hole-not-rerun h a st (c≡ , d≡ , _) x same =
    sweep-quiet cs t (written st) (run h a (written st)) c≡ d≡ x same

  play-consistent : ∀ (h : Host) as st → Consistent st → Consistent (play h as st)
  play-consistent h [] st ok = ok
  play-consistent h (a ∷ as) st ok = play-consistent h as (act h a st) (act-consistent h a st ok)

  play-written : ∀ (h : Host) as st → written (play h as st) ≡ replay h as (written st)
  play-written h [] st = refl
  play-written h (a ∷ as) st = play-written h as (act h a st)

  -- A consistent state shows the template filled from its cells and its
  -- tables.
  consistent-output : ∀ st → Consistent st →
    output st ≡ fill t (tables st) (fill-env t (written st) (written st))
  consistent-output (state vs c d tb n) (c≡ , _) = cong (fill t tb) (trans c≡ (cache-fill cs t vs))

------------------------------------------------------------------------
-- Agreement with the first render

-- The compiled view first shows what `ui.ssr` renders for the initial
-- cells.
start-agrees : ∀ {Γ} (cs : Cells Γ) {p} {@0 ε k} (v : View (Ref Γ) p ε k) vs →
  output cs (compile v) (start cs (compile v) vs) ≡ render (view-at vs v)
start-agrees cs v vs =
  trans (consistent-output cs (compile v) (start cs (compile v) vs)
      (start-consistent cs (compile v) vs))
    (compiled cs v vs (fst (mount cs (compile v) vs 0)) (mount-live cs (compile v) vs 0) vs)

-- After every action of a trace, the compiled view shows what `ui.ssr`
-- renders for the cells the actions wrote.
trace-agrees : ∀ {Γ} (cs : Cells Γ) {p} {@0 ε k} (v : View (Ref Γ) p ε k) (h : Host) as vs →
  output cs (compile v) (play cs (compile v) h as (start cs (compile v) vs)) ≡
    render (view-at (replay h as vs) v)
trace-agrees cs v h as vs =
  trans (consistent-output cs (compile v) st ok)
    (trans (compiled cs v (written st) (tables st) (snd (snd ok))
        (written st))
      (cong (λ ws → render (view-at ws v))
        (play-written cs (compile v) h as (start cs (compile v) vs))))
  where
  st = play cs (compile v) h as (start cs (compile v) vs)
  ok = play-consistent cs (compile v) h as (start cs (compile v) vs)
    (start-consistent cs (compile v) vs)
