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

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; length; _∈_)
open import prelude.logic using (⊤; tt; ⊥; ⊥-elim; _×_; _,_; fst; snd)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _≟ˢ_)
open import prelude.nat using (ℕ; zero; suc; _+_; _≟ℕ_)
open import signals.graph using
  ( Ctx; _∋_; here; there; Env; lookup; Mask; mark; none; Changes; bit
  ; unchanged-node; changed-node; positions; differs; flag-differs
  )
open import signals.dynamic using
  ( Reader; give; read; consult; _>>=ʳ_; value-bind; Same; Local; Agree
  ; Graph; ∅; signal; computed; Sources; eval; Patch; apply; propagate; values
  ; changed; deps; log; Step; sweep; Agrees; Reads; track; demand; log-demand
  ; reads-of; not-demanded; determined; meets; meets-false; meets-clear
  )
  renaming (value to result; run to evaluate; reads to footprint)
open import ui.availability using
  (Availability; ready; mayWait; _⊔_; ErrorName; rejected; network; remote)
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (tag-name; attr-name; encode)
open import ui.keyed using (Entry; _↦_; reconcile; keeps-nodes) renaming (lookup to node-of)
open import ui.core Backend using
  ( Prog; return; step; new-cell; write; update; sample-now; perform-task
  ; layer; Signal; observe; constant; map; combine; async; View; text; show
  ; element; void; switch; each; suspense; catch; island; nested; for
  ; Children; Props; attr; []; _∷_; Client; Action
  )
open import ui.ssr Backend using
  ( Id; Status; waiting; value; failed; Fault; fault; Avail; status; map-avail; both; current
  ; props; render; render-setup; children; items; choose; pick; settle; text-node
  ; listed; uncurried; map-status; pair-status
  ; element-node; void-node; attribute; concatenate; second; widen-left
  ; widen-right; Host
  )

------------------------------------------------------------------------
-- Cells and references

-- The cells of a view, each with a decision of equality, so that a write
-- that keeps a cell's value changes nothing downstream.
data Cells : Ctx → Set₁ where
  [] : Cells []
  _∷_ : ∀ {A Γ} → DecEq A → Cells Γ → Cells (A ∷ Γ)

-- A reference reads and writes one cell of a store. The compiled view
-- instantiates `ui.core`'s abstract references with these. A reference
-- also names the cells its getter reads, so that a hole knows what it
-- depends on.
record Ref (Γ : Ctx) (A : Set) : Set where
  constructor reference
  field
    get : Env Γ → A
    put : A → Env Γ → Env Γ
    cell : Mask Γ
    local : Local cell get

assign : ∀ {Γ A} → Γ ∋ A → A → Env Γ → Env Γ
assign here w (_ , vs) = w , vs
assign (there x) w (v , vs) = v , assign x w vs

same-mark : ∀ {Γ A} (x : Γ ∋ A) {old new : Env Γ} → Same (mark x none) old new →
  lookup new x ≡ lookup old x
same-mark here {_ , _} {_ , _} (s , _) = s refl
same-mark (there x) {_ , _} {_ , _} (_ , s) = same-mark x s

-- The reference to a cell of the store.
ref : ∀ {Γ A} → Γ ∋ A → Ref Γ A
ref x = reference (λ vs → lookup vs x) (assign x) (mark x none) (same-mark x)

-- A cell that a nested component creates keeps its initial value: only the
-- store's cells are written in this model.
fixed : ∀ {Γ A} → A → Ref Γ A
fixed a = reference (λ _ → a) (λ _ vs → vs) none (λ _ → refl)

------------------------------------------------------------------------
-- A view at the values of the cells

-- The view `ui.ssr` renders when every reference reads the store `vs`.
module _ {Γ : Ctx} (vs : Env Γ) where

  signal-at : ∀ {p} {@0 ε} {A} → Signal (Ref Γ) p ε A → Signal Id p ε A
  signal-at (observe r) = observe (Ref.get r vs)
  signal-at (constant x) = constant x
  signal-at (map f s) = map f (signal-at s)
  signal-at (combine f s t) = combine f (signal-at s) (signal-at t)
  signal-at (async s t) = async (signal-at s) t

  props-at : ∀ {p} {@0 ε} {t} → Props (Ref Γ) p ε t → Props Id p ε t
  props-at [] = []
  props-at (attr k s ∷ ps) = attr k (signal-at s) ∷ props-at ps

  view-at : ∀ {p} {@0 ε k} → View (Ref Γ) p ε k → View Id p ε k
  setup-at : ∀ {p} {@0 ε k} → Client (Ref Γ) (View (Ref Γ) p ε k) →
    Client Id (View Id p ε k)
  children-at : ∀ {p} {@0 ε k} → Children (Ref Γ) p ε k → Children Id p ε k

  -- Handlers do not take part in a render.
  view-at (text ⦃ i ⦄ s) = text ⦃ i ⦄ s
  view-at (show ⦃ i ⦄ s) = show ⦃ i ⦄ (signal-at s)
  view-at (element t ⦃ i ⦄ ps _ cs) = element t ⦃ i ⦄ (props-at ps) [] (children-at cs)
  view-at (void t ⦃ i ⦄ ⦃ j ⦄ ps _) = void t ⦃ i ⦄ ⦃ j ⦄ (props-at ps) []
  view-at (switch c a b) = switch (signal-at c) (view-at a) (view-at b)
  view-at (each s f) = each (signal-at s) (λ x → view-at (f x))
  view-at (suspense f c) = suspense (view-at f) (view-at c)
  view-at (catch f c) = catch (view-at f) (view-at c)
  view-at (island c) = island c
  view-at (nested c) = nested (setup-at c)
  view-at (for eq key s f) = for eq key (signal-at s) (λ x → view-at (f x))

  setup-at (return v) = return (view-at v)
  setup-at (step (new-cell x) k) = step (new-cell x) (λ a → setup-at (k (fixed a)))

  children-at [] = []
  children-at (v ∷ cs) = view-at v ∷ children-at cs

------------------------------------------------------------------------
-- Actions

-- Run an action against the store. A task is answered by the host; an
-- action that awaits a task still running, or one that failed, stops
-- there. An optimistic layer commits its result to the cell, shows its
-- update while the task runs, and is rolled back if the task fails.
run : ∀ {Γ B} → Host → Action (Ref Γ) B → Env Γ → Env Γ
run h (return _) vs = vs
run h (step (write r w) k) vs = run h (k tt) (Ref.put r w vs)
run h (step (update r f) k) vs = run h (k tt) (Ref.put r (f (Ref.get r vs)) vs)
run h (step (sample-now s) k) vs = run h (k (current (signal-at vs s))) vs
run {Γ} h (step (perform-task {A = A} t) k) vs = resume (h t)
  where
  resume : Status A → Env Γ
  resume waiting = vs
  resume (value x) = run h (k x) vs
  resume (failed _) = vs
run {Γ} h (step (layer {A = A} {B = B} r u t c) k) vs = resume (h t)
  where
  resume : Status B → Env Γ
  resume waiting = Ref.put r (u (Ref.get r vs)) vs
  resume (value x) = run h (k x) (Ref.put r (c (Ref.get r vs) x) vs)
  resume (failed _) = vs

-- The cells after a trace of actions.
replay : ∀ {Γ} → Host → List (Action (Ref Γ) ⊤) → Env Γ → Env Γ
replay h [] vs = vs
replay h (a ∷ as) vs = replay h as (run h a vs)

------------------------------------------------------------------------
-- Readers: the first render, reading only the cells it needs

-- These mirror `ui.ssr`'s first render step by step, but read a cell only
-- when the render reaches it: a switch reads the branch it shows, and a
-- list the items it has.
module _ {Γ : Ctx} where

  signal-reader : ∀ {p} {@0 ε} {A} → Signal (Ref Γ) p ε A → Reader Γ (Avail p A)
  signal-reader (observe r) = consult (Ref.cell r) (Ref.get r) (Ref.local r) give
  signal-reader (constant x) = give x
  signal-reader {p} (map f s) = signal-reader s >>=ʳ λ x → give (map-avail p f x)
  signal-reader (combine {p} {q} f s t) =
    signal-reader s >>=ʳ λ x → signal-reader t >>=ʳ λ y →
      give (map-avail (p ⊔ q) (uncurried f) (both p q x y))
  -- On the first load no result has arrived, whatever the source holds.
  signal-reader (async _ _) = give waiting

  props-reader : ∀ {p} {@0 ε} {t} → Props (Ref Γ) p ε t → Reader Γ (Avail p (List Attribute))
  props-reader [] = give []
  props-reader (_∷_ {p} {q} (attr k s) ps) =
    signal-reader s >>=ʳ λ x → props-reader ps >>=ʳ λ y →
      give (map-avail (p ⊔ q) (attribute (attr-name k)) (both p q (map-avail p (encode k) x) y))

  draw : ∀ {p} {@0 ε k} → View (Ref Γ) p ε k → Reader Γ (Avail p (List Node))
  draw-setup : ∀ {p} {@0 ε k} → Client (Ref Γ) (View (Ref Γ) p ε k) →
    Reader Γ (Avail p (List Node))
  draw-children : ∀ {p} {@0 ε k} → Children (Ref Γ) p ε k → Reader Γ (Avail p (List Node))
  draw-items : ∀ {q} {@0 φ k} {A} → (A → View (Ref Γ) q φ k) → List A →
    Reader Γ (Avail q (List Node))
  draw-choose : ∀ {q r} {@0 φ ψ k} → Bool → View (Ref Γ) q φ k → View (Ref Γ) r ψ k →
    Reader Γ (Avail (q ⊔ r) (List Node))
  draw-pick : ∀ {q r} {@0 φ ψ k} → View (Ref Γ) q φ k → View (Ref Γ) r ψ k → Status Bool →
    Reader Γ (Avail (q ⊔ r) (List Node))
  draw-settle : ∀ {@0 ε k} → View (Ref Γ) ready ε k → Status (List Node) →
    Reader Γ (List Node)

  draw (text s) = give (text-node s)
  draw {p} (show s) = signal-reader s >>=ʳ λ x → give (map-avail p text-node x)
  draw (element {p} {q} t ps _ cs) =
    props-reader ps >>=ʳ λ x → draw-children cs >>=ʳ λ y →
      give (map-avail (p ⊔ q) (element-node (tag-name t)) (both p q x y))
  draw {p} (void t ps _) = props-reader ps >>=ʳ λ x → give (map-avail p (void-node (tag-name t)) x)
  draw (switch {p} {q} {r} c a b) =
    signal-reader c >>=ʳ λ x → draw-pick a b (status p x) >>=ʳ λ y →
      give (map-avail (p ⊔ (q ⊔ r)) second (both p (q ⊔ r) x y))
  draw (each {p} {q} s f) =
    signal-reader s >>=ʳ λ x → draw-items f (listed (status p x)) >>=ʳ λ y →
      give (map-avail (p ⊔ q) second (both p q x y))
  draw (for {p} {q} _ _ s f) =
    signal-reader s >>=ʳ λ x → draw-items f (listed (status p x)) >>=ʳ λ y →
      give (map-avail (p ⊔ q) second (both p q x y))
  draw (suspense f c) = draw c >>=ʳ λ x → draw-settle f (status mayWait x)
  draw (catch _ c) = draw c
  draw (island c) = give (render-setup c)
  draw (nested c) = draw-setup c

  draw-setup (return v) = draw v
  draw-setup (step (new-cell x) k) = draw-setup (k (fixed x))

  draw-children [] = give []
  draw-children (_∷_ {p} {q} v cs) =
    draw v >>=ʳ λ x → draw-children cs >>=ʳ λ y →
      give (map-avail (p ⊔ q) concatenate (both p q x y))

  draw-items {ready} f [] = give []
  draw-items {mayWait} f [] = give (value [])
  draw-items {ready} f (a ∷ as) =
    draw (f a) >>=ʳ λ x → draw-items f as >>=ʳ λ y → give (x ++ y)
  draw-items {mayWait} f (a ∷ as) =
    draw (f a) >>=ʳ λ x → draw-items f as >>=ʳ λ y →
      give (map-status concatenate (pair-status x y))

  draw-choose {q} {r} true a b = draw a >>=ʳ λ x → give (widen-left q r x)
  draw-choose {q} {r} false a b = draw b >>=ʳ λ x → give (widen-right q r x)

  draw-pick a b (value β) = draw-choose β a b
  draw-pick a b waiting = draw-choose true a b
  draw-pick a b (failed _) = draw-choose true a b

  draw-settle f (value ns) = give ns
  draw-settle f waiting = draw f
  draw-settle f (failed _) = draw f

  -- Each reader gives what the first render gives.
  then : ∀ {A B : Set} (r : Reader Γ A) (g : A → B) (vs : Env Γ) →
    result (r >>=ʳ λ x → give (g x)) vs ≡ g (result r vs)
  then r g vs = value-bind r (λ x → give (g x)) vs

  then₂ : ∀ {A B C : Set} (r : Reader Γ A) (k : A → Reader Γ B) (g : A → B → C) (vs : Env Γ) →
    result (r >>=ʳ λ x → k x >>=ʳ λ y → give (g x y)) vs ≡ g (result r vs) (result (k (result r vs)) vs)
  then₂ r k g vs =
    trans (value-bind r (λ x → k x >>=ʳ λ y → give (g x y)) vs)
      (then (k (result r vs)) (g (result r vs)) vs)

  signal-read : ∀ {p} {@0 ε} {A} (s : Signal (Ref Γ) p ε A) (vs : Env Γ) →
    result (signal-reader s) vs ≡ current (signal-at vs s)
  signal-read (observe r) vs = refl
  signal-read (constant x) vs = refl
  signal-read {p} (map f s) vs =
    trans (then (signal-reader s) (map-avail p f) vs) (cong (map-avail p f) (signal-read s vs))
  signal-read (combine {p} {q} f s t) vs =
    trans (then₂ (signal-reader s) (λ _ → signal-reader t)
        (λ x y → map-avail (p ⊔ q) (uncurried f) (both p q x y)) vs)
      (cong₂ (λ x y → map-avail (p ⊔ q) (uncurried f) (both p q x y))
        (signal-read s vs) (signal-read t vs))
  signal-read (async _ _) vs = refl

  props-read : ∀ {p} {@0 ε} {t} (ps : Props (Ref Γ) p ε t) (vs : Env Γ) →
    result (props-reader ps) vs ≡ props (props-at vs ps)
  props-read [] vs = refl
  props-read (_∷_ {p} {q} (attr k s) ps) vs =
    trans (then₂ (signal-reader s) (λ _ → props-reader ps)
        (λ x y → map-avail (p ⊔ q) (attribute (attr-name k)) (both p q (map-avail p (encode k) x) y))
        vs)
      (cong₂ (λ x y → map-avail (p ⊔ q) (attribute (attr-name k)) (both p q (map-avail p (encode k) x) y))
        (signal-read s vs) (props-read ps vs))

  drawn : ∀ {p} {@0 ε k} (v : View (Ref Γ) p ε k) (vs : Env Γ) →
    result (draw v) vs ≡ render (view-at vs v)
  drawn-setup : ∀ {p} {@0 ε k} (c : Client (Ref Γ) (View (Ref Γ) p ε k)) (vs : Env Γ) →
    result (draw-setup c) vs ≡ render-setup (setup-at vs c)
  drawn-children : ∀ {p} {@0 ε k} (cs : Children (Ref Γ) p ε k) (vs : Env Γ) →
    result (draw-children cs) vs ≡ children (children-at vs cs)
  drawn-items : ∀ {q} {@0 φ k} {A} (f : A → View (Ref Γ) q φ k) (as : List A) (vs : Env Γ) →
    result (draw-items f as) vs ≡ items (λ a → view-at vs (f a)) as
  drawn-choose : ∀ {q r} {@0 φ ψ k} (β : Bool) (a : View (Ref Γ) q φ k)
    (b : View (Ref Γ) r ψ k) (vs : Env Γ) →
    result (draw-choose β a b) vs ≡ choose β (view-at vs a) (view-at vs b)
  drawn-pick : ∀ {q r} {@0 φ ψ k} (a : View (Ref Γ) q φ k) (b : View (Ref Γ) r ψ k)
    (x : Status Bool) (vs : Env Γ) →
    result (draw-pick a b x) vs ≡ pick (view-at vs a) (view-at vs b) x
  drawn-settle : ∀ {@0 ε k} (f : View (Ref Γ) ready ε k) (x : Status (List Node)) (vs : Env Γ) →
    result (draw-settle f x) vs ≡ settle (view-at vs f) x

  drawn (text s) vs = refl
  drawn {p} (show s) vs =
    trans (then (signal-reader s) (map-avail p text-node) vs)
      (cong (map-avail p text-node) (signal-read s vs))
  drawn (element {p} {q} t ps _ cs) vs =
    trans (then₂ (props-reader ps) (λ _ → draw-children cs)
        (λ x y → map-avail (p ⊔ q) (element-node (tag-name t)) (both p q x y)) vs)
      (cong₂ (λ x y → map-avail (p ⊔ q) (element-node (tag-name t)) (both p q x y))
        (props-read ps vs) (drawn-children cs vs))
  drawn {p} (void t ps _) vs =
    trans (then (props-reader ps) (map-avail p (void-node (tag-name t))) vs)
      (cong (map-avail p (void-node (tag-name t))) (props-read ps vs))
  drawn (switch {p} {q} {r} c a b) vs =
    trans (then₂ (signal-reader c) (λ x → draw-pick a b (status p x))
        (λ x y → map-avail (p ⊔ (q ⊔ r)) second (both p (q ⊔ r) x y)) vs)
      (trans
        (cong (λ x → map-avail (p ⊔ (q ⊔ r)) second
            (both p (q ⊔ r) x (result (draw-pick a b (status p x)) vs)))
          (signal-read c vs))
        (cong (λ y → map-avail (p ⊔ (q ⊔ r)) second (both p (q ⊔ r) (current (signal-at vs c)) y))
          (drawn-pick a b (status p (current (signal-at vs c))) vs)))
  drawn (each {p} {q} s f) vs =
    trans (then₂ (signal-reader s) (λ x → draw-items f (listed (status p x)))
        (λ x y → map-avail (p ⊔ q) second (both p q x y)) vs)
      (trans
        (cong (λ x → map-avail (p ⊔ q) second
            (both p q x (result (draw-items f (listed (status p x))) vs)))
          (signal-read s vs))
        (cong (λ y → map-avail (p ⊔ q) second (both p q (current (signal-at vs s)) y))
          (drawn-items f (listed (status p (current (signal-at vs s)))) vs)))
  drawn (for {p} {q} _ _ s f) vs =
    trans (then₂ (signal-reader s) (λ x → draw-items f (listed (status p x)))
        (λ x y → map-avail (p ⊔ q) second (both p q x y)) vs)
      (trans
        (cong (λ x → map-avail (p ⊔ q) second
            (both p q x (result (draw-items f (listed (status p x))) vs)))
          (signal-read s vs))
        (cong (λ y → map-avail (p ⊔ q) second (both p q (current (signal-at vs s)) y))
          (drawn-items f (listed (status p (current (signal-at vs s)))) vs)))
  drawn (suspense f c) vs =
    trans (value-bind (draw c) (λ x → draw-settle f (status mayWait x)) vs)
      (trans (cong (λ x → result (draw-settle f x) vs) (drawn c vs))
        (drawn-settle f (render (view-at vs c)) vs))
  drawn (catch _ c) vs = drawn c vs
  drawn (island c) vs = refl
  drawn (nested c) vs = drawn-setup c vs

  drawn-setup (return v) vs = drawn v vs
  drawn-setup (step (new-cell x) k) vs = drawn-setup (k (fixed x)) vs

  drawn-children [] vs = refl
  drawn-children (_∷_ {p} {q} v cs) vs =
    trans (then₂ (draw v) (λ _ → draw-children cs)
        (λ x y → map-avail (p ⊔ q) concatenate (both p q x y)) vs)
      (cong₂ (λ x y → map-avail (p ⊔ q) concatenate (both p q x y))
        (drawn v vs) (drawn-children cs vs))

  drawn-items {ready} f [] vs = refl
  drawn-items {mayWait} f [] vs = refl
  drawn-items {ready} f (a ∷ as) vs =
    trans (then₂ (draw (f a)) (λ _ → draw-items f as) _++_ vs)
      (cong₂ _++_ (drawn (f a) vs) (drawn-items f as vs))
  drawn-items {mayWait} f (a ∷ as) vs =
    trans (then₂ (draw (f a)) (λ _ → draw-items f as)
        (λ x y → map-status concatenate (pair-status x y)) vs)
      (cong₂ (λ x y → map-status concatenate (pair-status x y))
        (drawn (f a) vs) (drawn-items f as vs))

  drawn-choose {q} {r} true a b vs =
    trans (then (draw a) (widen-left q r) vs) (cong (widen-left q r) (drawn a vs))
  drawn-choose {q} {r} false a b vs =
    trans (then (draw b) (widen-right q r) vs) (cong (widen-right q r) (drawn b vs))

  drawn-pick a b (value β) vs = drawn-choose β a b vs
  drawn-pick a b waiting vs = drawn-choose true a b vs
  drawn-pick a b (failed _) vs = drawn-choose true a b vs

  drawn-settle f (value ns) vs = refl
  drawn-settle f waiting vs = drawn f vs
  drawn-settle f (failed _) vs = drawn f vs

------------------------------------------------------------------------
-- Templates

-- The newest value of an environment, and the rest.
top : ∀ {X Δ} → Env (X ∷ Δ) → X
top (x , _) = x

pop : ∀ {X Δ} → Env (X ∷ Δ) → Env Δ
pop (_ , vs) = vs

-- A value a hole holds, with its decision of equality and the reader that
-- computes it from the cells.
record Bind (Γ : Ctx) (X : Set) : Set₁ where
  constructor bind
  field
    eq : DecEq X
    reader : Reader Γ X

-- The value of a hole at the cells.
at : ∀ {Γ X} → Bind Γ X → Env Γ → X
at b vs = result (Bind.reader b) vs

-- A template is the static structure of a view with holes. `branch` keeps
-- both branches compiled and shows one; `region` is a hole whose whole
-- fragment is recomputed, used for nested components; `boundary` is a
-- Suspense boundary. A `listing` is a list whose items each mount their
-- own template: it adds no hole, and the runtime keeps its table beside
-- the graph. It keys an element by its position and value.
data Template (Γ : Ctx) : Availability → Set₁
data Attributes (Γ : Ctx) : Availability → Set₁
data Templates (Γ : Ctx) : Availability → Set₁

data Template Γ where
  static : ∀ {p} → Avail p (List Node) → Template Γ p
  bind-text : ∀ {p} → Bind Γ (Avail p String) → Template Γ p
  tag : ∀ {p q} → String → Attributes Γ p → Templates Γ q → Template Γ (p ⊔ q)
  void-tag : ∀ {p} → String → Attributes Γ p → Template Γ p
  branch : ∀ {p q r} → Bind Γ (Avail p Bool) → Template Γ q → Template Γ r →
    Template Γ (p ⊔ (q ⊔ r))
  region : ∀ {p} → Bind Γ (Avail p (List Node)) → Template Γ p
  boundary : Template Γ ready → Template Γ mayWait → Template Γ ready
  listing : ∀ {p q} {A K : Set} → (ℕ → A → K) → DecEq K → Reader Γ (Avail p (List A)) →
    (A → Template Γ q) → Template Γ (p ⊔ q)

data Attributes Γ where
  [] : Attributes Γ ready
  bind-attribute : ∀ {p q} → String → Bind Γ (Avail p (Maybe String)) →
    Attributes Γ q → Attributes Γ (p ⊔ q)

data Templates Γ where
  [] : Templates Γ ready
  _∷_ : ∀ {p q} → Template Γ p → Templates Γ q → Templates Γ (p ⊔ q)

------------------------------------------------------------------------
-- The tables of lists

-- A mounted item of a list: the element, its key and DOM node, and the
-- item's own state.
record Item (A K : Set) (M : A → Set) : Set where
  constructor item
  field
    datum : A
    entry : Entry K
    held : M datum

-- The table of a list: the list its reader gave last, the cells that
-- reader read, and the mounted items in order.
record Table (Γ : Ctx) (p : Availability) (A K : Set) (M : A → Set) : Set where
  constructor table
  field
    list : Avail p (List A)
    seen : Mask Γ
    members : List (Item A K M)

-- A template mounted over the cells: the values and reads of its graph,
-- and the tables of its lists.
record Mounted (Δ : Ctx) (T : Set) : Set where
  constructor mounted
  field
    cached : Env Δ
    recorded : Reads Δ
    inner : T

-- The items' output in order, joined as `ui.ssr.items` joins them.
fill-items : ∀ {q} {A K : Set} {M : A → Set} → (∀ x → M x → Avail q (List Node)) →
  List (Item A K M) → Avail q (List Node)
fill-items {ready} out [] = []
fill-items {mayWait} out [] = value []
fill-items {ready} out (item x _ m ∷ is) = out x m ++ fill-items out is
fill-items {mayWait} out (item x _ m ∷ is) =
  map-status concatenate (pair-status (out x m) (fill-items out is))

------------------------------------------------------------------------
-- Decisions of equality for the holes

name-eq : DecEq ErrorName
name-eq rejected rejected = yes refl
name-eq rejected network = no (λ ())
name-eq rejected remote = no (λ ())
name-eq network rejected = no (λ ())
name-eq network network = yes refl
name-eq network remote = no (λ ())
name-eq remote rejected = no (λ ())
name-eq remote network = no (λ ())
name-eq remote remote = yes refl

fault-eq : DecEq Fault
fault-eq (fault n m) (fault n′ m′) = both-eq (name-eq n n′) (m ≟ˢ m′)
  where
  both-eq : Dec (n ≡ n′) → Dec (m ≡ m′) → Dec (fault n m ≡ fault n′ m′)
  both-eq (yes refl) (yes refl) = yes refl
  both-eq (yes _) (no ne) = no (λ eq → ne (cong Fault.message eq))
  both-eq (no ne) _ = no (λ eq → ne (cong Fault.name eq))

status-eq : ∀ {X} → DecEq X → DecEq (Status X)
status-eq eq waiting waiting = yes refl
status-eq eq waiting (value _) = no (λ ())
status-eq eq waiting (failed _) = no (λ ())
status-eq eq (value _) waiting = no (λ ())
status-eq eq (value x) (value y) = map′ (cong value) (cong (unwrap x)) (eq x y)
  where
  unwrap : ∀ {X} → X → Status X → X
  unwrap d (value z) = z
  unwrap d _ = d
status-eq eq (value _) (failed _) = no (λ ())
status-eq eq (failed _) waiting = no (λ ())
status-eq eq (failed _) (value _) = no (λ ())
status-eq eq (failed e) (failed e′) = map′ (cong failed) (cong (cause e)) (fault-eq e e′)
  where
  cause : ∀ {X} → Fault → Status X → Fault
  cause d (failed z) = z
  cause d _ = d

avail-eq : ∀ p {X} → DecEq X → DecEq (Avail p X)
avail-eq ready eq = eq
avail-eq mayWait eq = status-eq eq

bool-eq : DecEq Bool
bool-eq true true = yes refl
bool-eq true false = no (λ ())
bool-eq false true = no (λ ())
bool-eq false false = yes refl

list-eq : ∀ {A : Set} → DecEq A → DecEq (List A)
list-eq eq [] [] = yes refl
list-eq eq [] (_ ∷ _) = no (λ ())
list-eq eq (_ ∷ _) [] = no (λ ())
list-eq eq (x ∷ xs) (y ∷ ys) = both-eq (eq x y) (list-eq eq xs ys)
  where
  both-eq : ∀ {A : Set} {x y : A} {xs ys} → Dec (x ≡ y) → Dec (xs ≡ ys) →
    Dec (_≡_ {A = List A} (x ∷ xs) (y ∷ ys))
  both-eq (yes refl) (yes refl) = yes refl
  both-eq (yes _) (no ne) = no (λ { refl → ne refl })
  both-eq (no ne) _ = no (λ { refl → ne refl })

maybe-eq : DecEq (Maybe String)
maybe-eq nothing nothing = yes refl
maybe-eq nothing (just _) = no (λ ())
maybe-eq (just _) nothing = no (λ ())
maybe-eq (just s) (just t) = map′ (cong just) (cong (unwrap s)) (s ≟ˢ t)
  where
  unwrap : String → Maybe String → String
  unwrap d nothing = d
  unwrap _ (just z) = z

------------------------------------------------------------------------
-- Compilation

module _ {Γ : Ctx} where

  compile : ∀ {p} {@0 ε k} → View (Ref Γ) p ε k → Template Γ p
  compile-props : ∀ {p} {@0 ε} {t} → Props (Ref Γ) p ε t → Attributes Γ p
  compile-children : ∀ {p} {@0 ε k} → Children (Ref Γ) p ε k → Templates Γ p

  compile (text s) = static (text-node s)
  compile {p} (show s) = bind-text (bind (avail-eq p _≟ˢ_) (signal-reader s))
  compile (element t ps _ cs) =
    tag (tag-name t) (compile-props ps) (compile-children cs)
  compile (void t ps _) = void-tag (tag-name t) (compile-props ps)
  compile (switch {p} c a b) =
    branch (bind (avail-eq p bool-eq) (signal-reader c)) (compile a) (compile b)
  -- A plain list keys its elements by position, a keyed list by its key.
  compile (each s f) = listing (λ i _ → i) _≟ℕ_ (signal-reader s) (λ x → compile (f x))
  compile (suspense f c) = boundary (compile f) (compile c)
  compile (catch _ c) = compile c
  compile (island c) = static (render-setup c)
  compile {p} (nested c) = region (bind (avail-eq p _≟ⁿˢ_) (draw-setup c))
  compile (for eq key s f) =
    listing (λ _ x → key x) eq (signal-reader s) (λ x → compile (f x))

  compile-props [] = []
  compile-props (_∷_ {p} (attr k s) ps) =
    bind-attribute (attr-name k)
      (bind (avail-eq p maybe-eq)
        (signal-reader s >>=ʳ λ x → give (map-avail p (encode k) x)))
      (compile-props ps)

  compile-children [] = []
  compile-children (v ∷ cs) = compile v ∷ compile-children cs

------------------------------------------------------------------------
-- The holes of a template, newest first on top of a context

  holes : ∀ {p} → Template Γ p → Ctx → Ctx
  holes-attributes : ∀ {p} → Attributes Γ p → Ctx → Ctx
  holes-list : ∀ {p} → Templates Γ p → Ctx → Ctx

  holes (static _) Δ = Δ
  holes (bind-text {p} _) Δ = Avail p String ∷ Δ
  holes (tag _ as ts) Δ = holes-list ts (holes-attributes as Δ)
  holes (void-tag _ as) Δ = holes-attributes as Δ
  holes (branch {p} _ a b) Δ = holes b (holes a (Avail p Bool ∷ Δ))
  holes (region {p} _) Δ = Avail p (List Node) ∷ Δ
  holes (boundary f c) Δ = holes c (holes f Δ)
  holes (listing _ _ _ _) Δ = Δ

  holes-attributes [] Δ = Δ
  holes-attributes (bind-attribute {p} _ _ as) Δ =
    holes-attributes as (Avail p (Maybe String) ∷ Δ)

  holes-list [] Δ = Δ
  holes-list (t ∷ ts) Δ = holes-list ts (holes t Δ)

  -- The values of the holes at the cells `e`, on top of `vs`.
  fill-env : ∀ {p Δ} (t : Template Γ p) → Env Γ → Env Δ → Env (holes t Δ)
  fill-env-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env Γ → Env Δ →
    Env (holes-attributes as Δ)
  fill-env-list : ∀ {p Δ} (ts : Templates Γ p) → Env Γ → Env Δ →
    Env (holes-list ts Δ)

  fill-env (static _) e vs = vs
  fill-env (bind-text b) e vs = at b e , vs
  fill-env (tag _ as ts) e vs = fill-env-list ts e (fill-env-attributes as e vs)
  fill-env (void-tag _ as) e vs = fill-env-attributes as e vs
  fill-env (branch c a b) e vs = fill-env b e (fill-env a e (at c e , vs))
  fill-env (region b) e vs = at b e , vs
  fill-env (boundary f c) e vs = fill-env c e (fill-env f e vs)
  fill-env (listing _ _ _ _) e vs = vs

  fill-env-attributes [] e vs = vs
  fill-env-attributes (bind-attribute _ b as) e vs =
    fill-env-attributes as e (at b e , vs)

  fill-env-list [] e vs = vs
  fill-env-list (t ∷ ts) e vs = fill-env-list ts e (fill-env t e vs)

  -- The context below a template's holes.
  rest : ∀ {p Δ} (t : Template Γ p) → Env (holes t Δ) → Env Δ
  rest-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env (holes-attributes as Δ) →
    Env Δ
  rest-list : ∀ {p Δ} (ts : Templates Γ p) → Env (holes-list ts Δ) → Env Δ

  rest (static _) vs = vs
  rest (bind-text _) (_ , vs) = vs
  rest (tag _ as ts) vs = rest-attributes as (rest-list ts vs)
  rest (void-tag _ as) vs = rest-attributes as vs
  rest (branch _ a b) vs = pop (rest a (rest b vs))
  rest (region _) (_ , vs) = vs
  rest (boundary f c) vs = rest f (rest c vs)
  rest (listing _ _ _ _) vs = vs

  rest-attributes [] vs = vs
  rest-attributes (bind-attribute _ _ as) vs = pop (rest-attributes as vs)

  rest-list [] vs = vs
  rest-list (t ∷ ts) vs = rest t (rest-list ts vs)

------------------------------------------------------------------------
-- The tables of a template's lists

  -- One table per list, each item holding its own mounted template.
  Tables : ∀ {p} → Template Γ p → Set
  Tables-list : ∀ {p} → Templates Γ p → Set

  Tables (static _) = ⊤
  Tables (bind-text _) = ⊤
  Tables (tag _ _ ts) = Tables-list ts
  Tables (void-tag _ _) = ⊤
  Tables (branch _ a b) = Tables a × Tables b
  Tables (region _) = ⊤
  Tables (boundary f c) = Tables f × Tables c
  Tables (listing {p} {A = A} {K} _ _ _ g) =
    Table Γ p A K (λ x → Mounted (holes (g x) Γ) (Tables (g x)))

  Tables-list [] = ⊤
  Tables-list (t ∷ ts) = Tables t × Tables-list ts

------------------------------------------------------------------------
-- The output of a template, read from its holes

  -- A list shows its items' templates filled from their own holes.
  fill : ∀ {p Δ} (t : Template Γ p) → Tables t → Env (holes t Δ) → Avail p (List Node)
  fill-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env (holes-attributes as Δ) →
    Avail p (List Attribute)
  fill-list : ∀ {p Δ} (ts : Templates Γ p) → Tables-list ts → Env (holes-list ts Δ) →
    Avail p (List Node)
  -- The two branches of a switch, read from the holes above its condition.
  fill-branch : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) → Tables a → Tables b →
    Env (holes b (holes a Δ)) → Bool → Avail (q ⊔ r) (List Node)
  fill-pick : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) → Tables a → Tables b →
    Env (holes b (holes a Δ)) → Status Bool → Avail (q ⊔ r) (List Node)
  condition : ∀ {p q r Δ} (a : Template Γ q) (b : Template Γ r) →
    Env (holes b (holes a (Avail p Bool ∷ Δ))) → Avail p Bool
  fill-settle : Status (List Node) → List Node → List Node

  fill (static ns) _ _ = ns
  fill (bind-text {p} _) _ (x , _) = map-avail p text-node x
  fill (tag {p} {q} n as ts) tb vs =
    map-avail (p ⊔ q) (element-node n)
      (both p q (fill-attributes as (rest-list ts vs)) (fill-list ts tb vs))
  fill (void-tag {p} n as) _ vs = map-avail p (void-node n) (fill-attributes as vs)
  fill (branch {p} {q} {r} _ a b) tb vs =
    map-avail (p ⊔ (q ⊔ r)) second
      (both p (q ⊔ r) (condition a b vs)
        (fill-pick a b (fst tb) (snd tb) vs (status p (condition a b vs))))
  fill (region _) _ (x , _) = x
  fill (boundary f c) tb vs = fill-settle (fill c (snd tb) vs) (fill f (fst tb) (rest c vs))
  fill (listing {p} {q} _ _ _ g) tb _ =
    map-avail (p ⊔ q) second
      (both p q (Table.list tb)
        (fill-items (λ x m → fill (g x) (Mounted.inner m) (Mounted.cached m)) (Table.members tb)))

  fill-attributes [] _ = []
  fill-attributes (bind-attribute {p} {q} n _ as) vs =
    map-avail (p ⊔ q) (attribute n)
      (both p q (top (rest-attributes as vs)) (fill-attributes as vs))

  fill-list [] _ _ = []
  fill-list (_∷_ {p} {q} t ts) tb vs =
    map-avail (p ⊔ q) concatenate
      (both p q (fill t (fst tb) (rest-list ts vs)) (fill-list ts (snd tb) vs))

  fill-branch {q} {r} a b ta tb vs true = widen-left q r (fill a ta (rest b vs))
  fill-branch {q} {r} a b ta tb vs false = widen-right q r (fill b tb vs)

  fill-pick a b ta tb vs (value β) = fill-branch a b ta tb vs β
  fill-pick a b ta tb vs waiting = fill-branch a b ta tb vs true
  fill-pick a b ta tb vs (failed _) = fill-branch a b ta tb vs true

  condition a b vs = top (rest a (rest b vs))

  fill-settle (value ns) _ = ns
  fill-settle waiting fallback = fallback
  fill-settle (failed _) fallback = fallback

------------------------------------------------------------------------
-- Holes filled from the cells

  rest-fill : ∀ {p Δ} (t : Template Γ p) (e : Env Γ) (vs : Env Δ) →
    rest t (fill-env t e vs) ≡ vs
  rest-fill-attributes : ∀ {p Δ} (as : Attributes Γ p) (e : Env Γ) (vs : Env Δ) →
    rest-attributes as (fill-env-attributes as e vs) ≡ vs
  rest-fill-list : ∀ {p Δ} (ts : Templates Γ p) (e : Env Γ) (vs : Env Δ) →
    rest-list ts (fill-env-list ts e vs) ≡ vs

  rest-fill (static _) e vs = refl
  rest-fill (bind-text _) e vs = refl
  rest-fill (tag _ as ts) e vs =
    trans (cong (rest-attributes as) (rest-fill-list ts e (fill-env-attributes as e vs)))
      (rest-fill-attributes as e vs)
  rest-fill (void-tag _ as) e vs = rest-fill-attributes as e vs
  rest-fill (branch c a b) e vs =
    cong pop
      (trans (cong (rest a) (rest-fill b e (fill-env a e (at c e , vs))))
        (rest-fill a e (at c e , vs)))
  rest-fill (region _) e vs = refl
  rest-fill (boundary f c) e vs =
    trans (cong (rest f) (rest-fill c e (fill-env f e vs))) (rest-fill f e vs)
  rest-fill (listing _ _ _ _) e vs = refl

  rest-fill-attributes [] e vs = refl
  rest-fill-attributes (bind-attribute _ b as) e vs =
    cong pop (rest-fill-attributes as e (at b e , vs))

  rest-fill-list [] e vs = refl
  rest-fill-list (t ∷ ts) e vs =
    trans (cong (rest t) (rest-fill-list ts e (fill-env t e vs))) (rest-fill t e vs)

  -- The hole of an attribute holds its encoded value.
  head-fill : ∀ {p Δ} (as : Attributes Γ p) {X : Set} (x : X) (e : Env Γ)
    (vs : Env Δ) → rest-attributes as (fill-env-attributes as e (x , vs)) ≡ (x , vs)
  head-fill as x e vs = rest-fill-attributes as e (x , vs)

  -- An attribute list compiles to holes that hold its encoded values.
  compiled-props : ∀ {p} {@0 ε} {t} {Δ} (ps : Props (Ref Γ) p ε t) (e : Env Γ)
    (vs : Env Δ) →
    fill-attributes (compile-props ps) (fill-env-attributes (compile-props ps) e vs) ≡
      props (props-at e ps)

  compiled-props [] e vs = refl
  compiled-props (_∷_ {p} {q} (attr k s) ps) e vs =
    cong (map-avail (p ⊔ q) (attribute (attr-name k)))
      (cong₂ (both p q)
        (trans (cong top (head-fill (compile-props ps) X e vs))
          (trans (then (signal-reader s) (map-avail p (encode k)) e)
            (cong (map-avail p (encode k)) (signal-read s e))))
        (compiled-props ps e (X , vs)))
    where
    X = result (signal-reader s >>=ʳ λ x → give (map-avail p (encode k) x)) e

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
