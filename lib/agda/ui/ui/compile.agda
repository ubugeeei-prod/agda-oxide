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
-- of a list, a keyed list or a nested component. An action writes the
-- cells; one sweep then reruns only the holes that read a cell that
-- changed, and the template filled from the holes is the DOM.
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
open import prelude.equality using (_≡_; refl; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.logic using (⊤; tt; _×_; _,_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String; _≟ˢ_)
open import prelude.nat using (ℕ)
open import signals.graph using
  ( Ctx; _∋_; here; there; Env; lookup; Mask; mark; none; Changes; bit
  ; unchanged-node; positions
  )
open import signals.dynamic using
  ( Reader; give; read; consult; _>>=ʳ_; value-bind; Same; Local; Agree
  ; Graph; ∅; signal; computed; Sources; eval; Patch; apply; propagate; values
  ; changed; deps; log; Step; sweep; Agrees; Reads; track; demand; log-demand
  ; reads-of; not-demanded
  )
  renaming (value to result)
open import ui.availability using
  (Availability; ready; mayWait; _⊔_; ErrorName; rejected; network; remote)
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (tag-name; attr-name; encode)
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
-- fragment is recomputed, used for lists and nested components; `boundary`
-- is a Suspense boundary.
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

data Attributes Γ where
  [] : Attributes Γ ready
  bind-attribute : ∀ {p q} → String → Bind Γ (Avail p (Maybe String)) →
    Attributes Γ q → Attributes Γ (p ⊔ q)

data Templates Γ where
  [] : Templates Γ ready
  _∷_ : ∀ {p q} → Template Γ p → Templates Γ q → Templates Γ (p ⊔ q)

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
  compile (each {p} {q} s f) = region (bind (avail-eq (p ⊔ q) _≟ⁿˢ_) (draw (each s f)))
  compile (suspense f c) = boundary (compile f) (compile c)
  compile (catch _ c) = compile c
  compile (island c) = static (render-setup c)
  compile {p} (nested c) = region (bind (avail-eq p _≟ⁿˢ_) (draw-setup c))
  compile (for {p} {q} eq key s f) =
    region (bind (avail-eq (p ⊔ q) _≟ⁿˢ_) (draw (for eq key s f)))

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

  rest-attributes [] vs = vs
  rest-attributes (bind-attribute _ _ as) vs = pop (rest-attributes as vs)

  rest-list [] vs = vs
  rest-list (t ∷ ts) vs = rest t (rest-list ts vs)

------------------------------------------------------------------------
-- The output of a template, read from its holes

  fill : ∀ {p Δ} (t : Template Γ p) → Env (holes t Δ) → Avail p (List Node)
  fill-attributes : ∀ {p Δ} (as : Attributes Γ p) → Env (holes-attributes as Δ) →
    Avail p (List Attribute)
  fill-list : ∀ {p Δ} (ts : Templates Γ p) → Env (holes-list ts Δ) →
    Avail p (List Node)
  -- The two branches of a switch, read from the holes above its condition.
  fill-branch : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) →
    Env (holes b (holes a Δ)) → Bool → Avail (q ⊔ r) (List Node)
  fill-pick : ∀ {q r Δ} (a : Template Γ q) (b : Template Γ r) →
    Env (holes b (holes a Δ)) → Status Bool → Avail (q ⊔ r) (List Node)
  condition : ∀ {p q r Δ} (a : Template Γ q) (b : Template Γ r) →
    Env (holes b (holes a (Avail p Bool ∷ Δ))) → Avail p Bool
  fill-settle : Status (List Node) → List Node → List Node

  fill (static ns) _ = ns
  fill (bind-text {p} _) (x , _) = map-avail p text-node x
  fill (tag {p} {q} n as ts) vs =
    map-avail (p ⊔ q) (element-node n)
      (both p q (fill-attributes as (rest-list ts vs)) (fill-list ts vs))
  fill (void-tag {p} n as) vs = map-avail p (void-node n) (fill-attributes as vs)
  fill (branch {p} {q} {r} _ a b) vs =
    map-avail (p ⊔ (q ⊔ r)) second
      (both p (q ⊔ r) (condition a b vs)
        (fill-pick a b vs (status p (condition a b vs))))
  fill (region _) (x , _) = x
  fill (boundary f c) vs = fill-settle (fill c vs) (fill f (rest c vs))

  fill-attributes [] _ = []
  fill-attributes (bind-attribute {p} {q} n _ as) vs =
    map-avail (p ⊔ q) (attribute n)
      (both p q (top (rest-attributes as vs)) (fill-attributes as vs))

  fill-list [] _ = []
  fill-list (_∷_ {p} {q} t ts) vs =
    map-avail (p ⊔ q) concatenate (both p q (fill t (rest-list ts vs)) (fill-list ts vs))

  fill-branch {q} {r} a b vs true = widen-left q r (fill a (rest b vs))
  fill-branch {q} {r} a b vs false = widen-right q r (fill b vs)

  fill-pick a b vs (value β) = fill-branch a b vs β
  fill-pick a b vs waiting = fill-branch a b vs true
  fill-pick a b vs (failed _) = fill-branch a b vs true

  condition a b vs = top (rest a (rest b vs))

  fill-settle (value ns) _ = ns
  fill-settle waiting fallback = fallback
  fill-settle (failed _) fallback = fallback

------------------------------------------------------------------------
-- The compiled template renders what `ui.ssr` renders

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

  compiled : ∀ {p} {@0 ε k} {Δ} (v : View (Ref Γ) p ε k) (e : Env Γ) (vs : Env Δ) →
    fill (compile v) (fill-env (compile v) e vs) ≡ render (view-at e v)
  compiled-props : ∀ {p} {@0 ε} {t} {Δ} (ps : Props (Ref Γ) p ε t) (e : Env Γ)
    (vs : Env Δ) →
    fill-attributes (compile-props ps) (fill-env-attributes (compile-props ps) e vs) ≡
      props (props-at e ps)
  compiled-children : ∀ {p} {@0 ε k} {Δ} (cs : Children (Ref Γ) p ε k) (e : Env Γ)
    (vs : Env Δ) →
    fill-list (compile-children cs) (fill-env-list (compile-children cs) e vs) ≡
      children (children-at e cs)

  compiled (text s) e vs = refl
  compiled {p} (show s) e vs = cong (map-avail p text-node) (signal-read s e)
  compiled (element {p} {q} t ps _ cs) e vs =
    cong (map-avail (p ⊔ q) (element-node (tag-name t)))
      (cong₂ (both p q)
        (trans
          (cong (fill-attributes (compile-props ps))
            (rest-fill-list (compile-children cs) e
              (fill-env-attributes (compile-props ps) e vs)))
          (compiled-props ps e vs))
        (compiled-children cs e (fill-env-attributes (compile-props ps) e vs)))
  compiled (void t ps _) e vs = cong (map-avail _ (void-node (tag-name t))) (compiled-props ps e vs)
  compiled (switch {p} {q} {r} c a b) e vs =
    trans
      (cong (λ x → map-avail (p ⊔ (q ⊔ r)) second
          (both p (q ⊔ r) x (fill-pick ca cb W (status p x))))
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
    branch-at : ∀ β → fill-branch ca cb W β ≡ choose β (view-at e a) (view-at e b)
    branch-at true =
      cong (widen-left q r)
        (trans (cong (fill ca) below-b) (compiled a e (C , vs)))
    branch-at false = cong (widen-right q r) (compiled b e (fill-env ca e (C , vs)))
    picked : ∀ s → fill-pick ca cb W s ≡ pick (view-at e a) (view-at e b) s
    picked (value β) = branch-at β
    picked waiting = branch-at true
    picked (failed _) = branch-at true
  compiled (each s f) e vs = drawn (each s f) e
  compiled (suspense f c) e vs =
    trans
      (cong₂ fill-settle (compiled c e (fill-env (compile f) e vs))
        (trans (cong (fill (compile f)) (rest-fill (compile c) e (fill-env (compile f) e vs)))
          (compiled f e vs)))
      (settled (render (view-at e c)))
    where
    settled : ∀ s → fill-settle s (render (view-at e f)) ≡ settle (view-at e f) s
    settled (value ns) = refl
    settled waiting = refl
    settled (failed _) = refl
  compiled (catch _ c) e vs = compiled c e vs
  compiled (island c) e vs = refl
  compiled (nested c) e vs = drawn-setup c e
  compiled (for eq key s f) e vs = drawn (for eq key s f) e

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

  compiled-children [] e vs = refl
  compiled-children (_∷_ {p} {q} v cs) e vs =
    cong (map-avail (p ⊔ q) concatenate)
      (cong₂ (both p q)
        (trans
          (cong (fill (compile v))
            (rest-fill-list (compile-children cs) e (fill-env (compile v) e vs)))
          (compiled v e vs))
        (compiled-children cs e (fill-env (compile v) e vs)))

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
-- The compiled runtime

module _ {Γ : Ctx} (cs : Cells Γ) {p : Availability} (t : Template Γ p) where

  wiring : Graph (holes t Γ)
  wiring = wire t (store cs) base

  record State : Set where
    constructor state
    field
      -- The written values of the cells.
      written : Env Γ
      -- The value of every node of the graph.
      cache : Env (holes t Γ)
      -- What each hole read in its last evaluation.
      reads : Reads (holes t Γ)

  open State public using (written; cache; reads)

  start : Env Γ → State
  start vs =
    state vs (eval wiring (src t base (sources cs vs))) (track wiring (src t base (sources cs vs)))

  -- The batch of an action: every cell gets its new value.
  sweep-after : Env Γ → State → Step (holes t Γ)
  sweep-after vs st = propagate wiring (batch t base (write-all cs vs)) (cache st) (reads st)

  -- Run an action on the cells, then sweep the change through the graph
  -- once. Only the holes that read a changed cell rerun.
  act : Host → Action (Ref Γ) ⊤ → State → State
  act h a st =
    state (run h a (written st)) (values (sweep-after (run h a (written st)) st))
      (deps (sweep-after (run h a (written st)) st))

  play : Host → List (Action (Ref Γ) ⊤) → State → State
  play h [] st = st
  play h (a ∷ as) st = play h as (act h a st)

  -- What the DOM shows: the template filled from the holes.
  output : State → Avail p (List Node)
  output st = fill t (cache st)

  -- The cache is the graph evaluated from scratch on the written cells, and
  -- the reads are those of that evaluation.
  Consistent : State → Set
  Consistent st =
    (cache st ≡ eval wiring (src t base (sources cs (written st)))) ×
    (reads st ≡ track wiring (src t base (sources cs (written st))))

  start-consistent : ∀ vs → Consistent (start vs)
  start-consistent vs = refl , refl

  -- Glitch freedom of the sweep keeps the cache and the reads consistent.
  act-consistent : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st → Consistent (act h a st)
  act-consistent h a (state vs c d) (refl , refl) =
    trans (Agrees.consistent (sweep wiring S P)) (cong (eval wiring) new-sources) ,
    trans (Agrees.tracked (sweep wiring S P)) (cong (track wiring) new-sources)
    where
    vs′ = run h a vs
    S = src t base (sources cs vs)
    P = batch t base (write-all cs vs′)
    new-sources : apply wiring P S ≡ src t base (sources cs vs′)
    new-sources =
      trans (apply-batch t base (write-all cs vs′) (sources cs vs))
        (cong (src t base) (apply-all cs vs′ (sources cs vs)))

  -- After an action, a hole whose change bit is clear keeps its value, and
  -- one whose bit is set changed.
  act-exact : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st →
    Changes (changed (sweep-after (run h a (written st)) st)) (cache st)
      (values (sweep-after (run h a (written st)) st))
  act-exact h a (state vs c d) (refl , refl) =
    Agrees.exact (sweep wiring (src t base (sources cs vs))
      (batch t base (write-all cs (run h a vs))))

  hole-kept : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st → ∀ {X} (x : holes t Γ ∋ X) →
    bit (changed (sweep-after (run h a (written st)) st)) x ≡ false →
    lookup (cache (act h a st)) x ≡ lookup (cache st) x
  hole-kept h a st ok x clear = unchanged-node x (act-exact h a st ok) clear

  -- An action reruns exactly the holes whose last reads changed: the
  -- sweep's log lists the positions `demand` selects ...
  act-log : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st →
    log (sweep-after (run h a (written st)) st) ≡
      positions (demand wiring (changed (sweep-after (run h a (written st)) st)) (reads st))
  act-log h a st =
    log-demand wiring (batch t base (write-all cs (run h a (written st)))) (cache st) (reads st)

  -- ... and a hole none of whose last reads changed is not among them.
  hole-not-rerun : ∀ (h : Host) (a : Action (Ref Γ) ⊤) st → Consistent st →
    ∀ {X} (x : holes t Γ ∋ X) → Agree (reads-of (reads st) x) (cache st) (cache (act h a st)) →
    bit (demand wiring (changed (sweep-after (run h a (written st)) st)) (reads st)) x ≡ false
  hole-not-rerun h a st ok x same =
    not-demanded wiring _ (reads st) x (act-exact h a st ok) same

  play-consistent : ∀ (h : Host) as st → Consistent st → Consistent (play h as st)
  play-consistent h [] st ok = ok
  play-consistent h (a ∷ as) st ok = play-consistent h as (act h a st) (act-consistent h a st ok)

  play-written : ∀ (h : Host) as st → written (play h as st) ≡ replay h as (written st)
  play-written h [] st = refl
  play-written h (a ∷ as) st = play-written h as (act h a st)

  -- A consistent state shows the template filled from its cells.
  consistent-output : ∀ st → Consistent st →
    output st ≡ fill t (fill-env t (written st) (written st))
  consistent-output (state vs c d) (refl , _) =
    cong (fill t)
      (trans (eval-wire t (store cs) base (sources cs vs))
        (cong (λ ws → fill-env t ws ws) (eval-store cs vs)))

------------------------------------------------------------------------
-- Agreement with the first render

-- The compiled view first shows what `ui.ssr` renders for the initial
-- cells.
start-agrees : ∀ {Γ} (cs : Cells Γ) {p} {@0 ε k} (v : View (Ref Γ) p ε k) vs →
  output cs (compile v) (start cs (compile v) vs) ≡ render (view-at vs v)
start-agrees cs v vs =
  trans (consistent-output cs (compile v) (start cs (compile v) vs) (refl , refl))
    (compiled v vs vs)

-- After every action of a trace, the compiled view shows what `ui.ssr`
-- renders for the cells the actions wrote.
trace-agrees : ∀ {Γ} (cs : Cells Γ) {p} {@0 ε k} (v : View (Ref Γ) p ε k) (h : Host) as vs →
  output cs (compile v) (play cs (compile v) h as (start cs (compile v) vs)) ≡
    render (view-at (replay h as vs) v)
trace-agrees cs v h as vs =
  trans (consistent-output cs (compile v) st
      (play-consistent cs (compile v) h as (start cs (compile v) vs) (refl , refl)))
    (trans (cong (λ ws → fill (compile v) (fill-env (compile v) ws ws))
        (play-written cs (compile v) h as (start cs (compile v) vs)))
      (compiled v (replay h as vs) (replay h as vs)))
  where
  st = play cs (compile v) h as (start cs (compile v) vs)
