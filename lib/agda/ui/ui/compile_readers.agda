{-# OPTIONS --safe --without-K --erasure #-}

module ui.compile_readers (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (DecEq)
open import prelude.equality using (_≡_; refl; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.logic using (⊤; tt; _,_)
open import signals.graph using (Ctx; _∋_; here; there; Env; lookup; Mask; mark; none)
open import signals.dynamic using (Reader; give; consult; _>>=ʳ_; value-bind; Same; Local)
  renaming (value to result)
open import ui.availability using (ready; mayWait; _⊔_)
open import ui.dom using (Node; Attribute)
open import ui.html using (tag-name; attr-name; encode)
open import ui.core Backend using
  ( return; step; new-cell; write; update; sample-now; perform-task; layer; Signal
  ; observe; constant; map; combine; async; View; text; show; element; void; switch; each
  ; suspense; catch; island; nested; for; Children; Props; attr; []; _∷_; Client; Action
  )
open import ui.ssr_render Backend using
  ( Id; Status; waiting; value; failed; Avail; status; map-avail; both; current; props
  ; render; render-setup; children; items; choose; pick; settle; text-node; listed
  ; uncurried; map-status; pair-status; element-node; void-node; attribute; concatenate
  ; second; widen-left; widen-right; Host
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
