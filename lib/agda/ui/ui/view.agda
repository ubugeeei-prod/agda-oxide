{-# OPTIONS --safe --without-K #-}

-- Views and their update plans, after Solid's compiled templates.
--
-- A view describes a DOM tree over the nodes of a signal graph: static
-- elements and text, text and attributes bound to signal nodes, switches
-- on Boolean nodes, and lists drawn from list nodes. `render` builds the
-- tree for an environment of signal values. `plan` builds, from the change
-- mask of a sweep alone, the patch that brings the tree up to date. There
-- is no virtual DOM: the plan never inspects the old tree, and it touches
-- only the parts bound to changed nodes.
module ui.view where

open import prelude.bool using (Bool; true; false)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_,_)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.string using (String)
open import signals.graph using (Ctx; Graph; Env; _∋_; lookup; Mask; bit; Write)
open import ui.dom using
  ( Node; text; element; Attribute; Patch; keep; set-text; replace; update
  ; Children; each-child; set-children; patch; patch-attributes
  ; patch-children; patch-each
  )
open import ui.html using
  ( Tag; Kind; phrasing; _⊑_; produces; Content; void; holds; content
  ; tag-name; Attr; attr-name; encode; Event; Holds
  )

-- A live view may bind signals; a fixed view renders the same tree in
-- every environment.
data Mode : Set where
  fixed live : Mode

data Prop {Γ : Ctx} (G : Graph Γ) : Mode → Tag → Set₁ where
  static : ∀ {m t A} → Attr t A → A → Prop G m t
  bound : ∀ {t A} → Attr t A → Γ ∋ A → Prop G live t

-- A handler reads the current values and returns the writes of one batch.
data Handler {Γ : Ctx} (G : Graph Γ) (t : Tag) : Set₁ where
  on : ∀ {P} → Event t P → (P → Env Γ → List (Write G)) → Handler G t

data View {Γ : Ctx} (G : Graph Γ) : Mode → Kind → Set₁
data Kids {Γ : Ctx} (G : Graph Γ) (m : Mode) : Content → Set₁

data View {Γ} G where
  text : ∀ {m k} ⦃ _ : phrasing ⊑ k ⦄ → String → View G m k
  show : ∀ {k A} ⦃ _ : phrasing ⊑ k ⦄ → Γ ∋ A → (A → String) → View G live k
  element : ∀ {m k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ → List (Prop G m t) →
    List (Handler G t) → Kids G m (content t) → View G m k
  switch : ∀ {k} → Γ ∋ Bool → View G live k → View G live k → View G live k
  each : ∀ {k c A} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ ⦃ _ : Holds (content t) c ⦄ →
    List (Prop G live t) → List (Handler G t) → Γ ∋ List A →
    (A → View G fixed c) → View G live k

data Kids {Γ} G m where
  none : Kids G m void
  kids : ∀ {k} → List (View G m k) → Kids G m (holds k)

------------------------------------------------------------------------
-- Rendering from scratch

module _ {Γ : Ctx} {G : Graph Γ} where

  render-props : ∀ {m t} → List (Prop G m t) → Env Γ → List Attribute
  render-props [] _ = []
  render-props (static k v ∷ ps) vs = (attr-name k , encode k v) ∷ render-props ps vs
  render-props (bound k x ∷ ps) vs =
    (attr-name k , encode k (lookup vs x)) ∷ render-props ps vs

  render : ∀ {m k} → View G m k → Env Γ → Node
  render-kids : ∀ {m c} → Kids G m c → Env Γ → List Node
  render-list : ∀ {m k} → List (View G m k) → Env Γ → List Node
  render-items : ∀ {A c} → (A → View G fixed c) → List A → Env Γ → List Node
  choose : ∀ {k} → Bool → View G live k → View G live k → Env Γ → Node

  render (text s) _ = text s
  render (show x f) vs = text (f (lookup vs x))
  render (element t ps _ ks) vs =
    element (tag-name t) (render-props ps vs) (render-kids ks vs)
  render (switch x a b) vs = choose (lookup vs x) a b vs
  render (each t ps _ x f) vs =
    element (tag-name t) (render-props ps vs) (render-items f (lookup vs x) vs)

  render-kids none _ = []
  render-kids (kids cs) vs = render-list cs vs

  render-list [] _ = []
  render-list (c ∷ cs) vs = render c vs ∷ render-list cs vs

  render-items f [] _ = []
  render-items f (a ∷ as) vs = render (f a) vs ∷ render-items f as vs

  choose true a _ vs = render a vs
  choose false _ b vs = render b vs

------------------------------------------------------------------------
-- Update plans

  when : Bool → Patch → Patch
  when true p = p
  when false _ = keep

  setting : Bool → Maybe String → Maybe (Maybe String)
  setting true v = just v
  setting false _ = nothing

  plan-props : ∀ {t} → List (Prop G live t) → Mask Γ → Env Γ →
    List (Maybe (Maybe String))
  plan-props [] _ _ = []
  plan-props (static _ _ ∷ ps) m vs = nothing ∷ plan-props ps m vs
  plan-props (bound k x ∷ ps) m vs =
    setting (bit m x) (encode k (lookup vs x)) ∷ plan-props ps m vs

  plan : ∀ {k} → View G live k → Mask Γ → Env Γ → Patch
  plan-kids : ∀ {c} → Kids G live c → Mask Γ → Env Γ → Children
  plan-list : ∀ {k} → List (View G live k) → Mask Γ → Env Γ → List Patch
  plan-switch : ∀ {k} → Bool → Bool → View G live k → View G live k →
    Mask Γ → Env Γ → Patch
  plan-items : ∀ {A c} → Bool → (A → View G fixed c) → List A → Env Γ →
    Children

  plan (text _) _ _ = keep
  plan (show x f) m vs = when (bit m x) (set-text (f (lookup vs x)))
  plan (element _ ps _ ks) m vs = update (plan-props ps m vs) (plan-kids ks m vs)
  plan (switch x a b) m vs = plan-switch (bit m x) (lookup vs x) a b m vs
  plan (each _ ps _ x f) m vs =
    update (plan-props ps m vs) (plan-items (bit m x) f (lookup vs x) vs)

  plan-kids none _ _ = each-child []
  plan-kids (kids cs) m vs = each-child (plan-list cs m vs)

  plan-list [] _ _ = []
  plan-list (c ∷ cs) m vs = plan c m vs ∷ plan-list cs m vs

  -- A switch whose condition changed replaces its subtree; one whose
  -- condition held patches the branch it shows.
  plan-switch true c a b _ vs = replace (choose c a b vs)
  plan-switch false true a _ m vs = plan a m vs
  plan-switch false false _ b m vs = plan b m vs

  -- A list whose node changed is rendered afresh; its items are fixed, so
  -- an unchanged list keeps every child.
  plan-items true f as vs = set-children (render-items f as vs)
  plan-items false _ _ _ = each-child []

------------------------------------------------------------------------
-- No virtual DOM: an update plan equals rendering afresh

  -- A mask is sound for two environments when every node it leaves clear
  -- holds the same value in both. The exact masks of `signals.graph` are.
  Stable : Mask Γ → Env Γ → Env Γ → Set₁
  Stable m old new = ∀ {A} (x : Γ ∋ A) → bit m x ≡ false →
    lookup new x ≡ lookup old x

  render-props-fixed : ∀ {t} (ps : List (Prop G fixed t)) (old new : Env Γ) →
    render-props ps old ≡ render-props ps new
  render-props-fixed [] _ _ = refl
  render-props-fixed (static k v ∷ ps) old new =
    cong ((attr-name k , encode k v) ∷_) (render-props-fixed ps old new)

  -- A fixed view renders the same tree in every environment.
  render-fixed : ∀ {k} (v : View G fixed k) (old new : Env Γ) →
    render v old ≡ render v new
  render-fixed-kids : ∀ {c} (ks : Kids G fixed c) (old new : Env Γ) →
    render-kids ks old ≡ render-kids ks new
  render-fixed-list : ∀ {k} (cs : List (View G fixed k)) (old new : Env Γ) →
    render-list cs old ≡ render-list cs new

  render-fixed (text _) _ _ = refl
  render-fixed (element t ps _ ks) old new =
    cong₂ (ui.dom.element (tag-name t)) (render-props-fixed ps old new)
      (render-fixed-kids ks old new)

  render-fixed-kids none _ _ = refl
  render-fixed-kids (kids cs) old new = render-fixed-list cs old new

  render-fixed-list [] _ _ = refl
  render-fixed-list (c ∷ cs) old new =
    cong₂ _∷_ (render-fixed c old new) (render-fixed-list cs old new)

  render-items-fixed : ∀ {A c} (f : A → View G fixed c) (as : List A)
    (old new : Env Γ) → render-items f as old ≡ render-items f as new
  render-items-fixed f [] _ _ = refl
  render-items-fixed f (a ∷ as) old new =
    cong₂ _∷_ (render-fixed (f a) old new) (render-items-fixed f as old new)

  module _ {m : Mask Γ} {old new : Env Γ} (stable : Stable m old new) where

    patch-props : ∀ {t} (ps : List (Prop G live t)) →
      patch-attributes (plan-props ps m new) (render-props ps old) ≡
        render-props ps new
    patch-props [] = refl
    patch-props (static k v ∷ ps) =
      cong ((attr-name k , encode k v) ∷_) (patch-props ps)
    patch-props (bound k x ∷ ps) = settle (bit m x) refl
      where
      settle : ∀ b → bit m x ≡ b →
        patch-attributes (setting b (encode k (lookup new x)) ∷ plan-props ps m new)
          ((attr-name k , encode k (lookup old x)) ∷ render-props ps old) ≡
        (attr-name k , encode k (lookup new x)) ∷ render-props ps new
      settle true _ = cong ((attr-name k , encode k (lookup new x)) ∷_)
        (patch-props ps)
      settle false clear =
        cong₂ (λ v rest → (attr-name k , encode k v) ∷ rest)
          (sym (stable x clear)) (patch-props ps)

    -- The no-VDOM correctness theorem: applying the plan to the old
    -- rendering gives the new rendering.
    plan-correct : ∀ {k} (v : View G live k) →
      patch (plan v m new) (render v old) ≡ render v new
    plan-correct-kids : ∀ {c} (ks : Kids G live c) →
      patch-children (plan-kids ks m new) (render-kids ks old) ≡
        render-kids ks new
    plan-correct-list : ∀ {k} (cs : List (View G live k)) →
      patch-each (plan-list cs m new) (render-list cs old) ≡ render-list cs new
    plan-correct-switch : ∀ {k} (β c c′ : Bool) (a b : View G live k) →
      (β ≡ false → c′ ≡ c) →
      patch (plan-switch β c′ a b m new) (choose c a b old) ≡ choose c′ a b new
    plan-correct-items : ∀ {A c} (β : Bool) (f : A → View G fixed c)
      (as as′ : List A) → (β ≡ false → as′ ≡ as) →
      patch-children (plan-items β f as′ new) (render-items f as old) ≡
        render-items f as′ new

    plan-correct (text _) = refl
    plan-correct (show x f) = settle (bit m x) refl
      where
      settle : ∀ b → bit m x ≡ b →
        patch (when b (set-text (f (lookup new x)))) (text (f (lookup old x))) ≡
          text (f (lookup new x))
      settle true _ = refl
      settle false clear = cong (λ v → ui.dom.text (f v)) (sym (stable x clear))
    plan-correct (element t ps _ ks) =
      cong₂ (ui.dom.element (tag-name t)) (patch-props ps) (plan-correct-kids ks)
    plan-correct (switch x a b) =
      plan-correct-switch (bit m x) (lookup old x) (lookup new x) a b
        (stable x)
    plan-correct (each t ps _ x f) =
      cong₂ (ui.dom.element (tag-name t)) (patch-props ps)
        (plan-correct-items (bit m x) f (lookup old x) (lookup new x)
          (stable x))

    plan-correct-kids none = refl
    plan-correct-kids (kids cs) = plan-correct-list cs

    plan-correct-list [] = refl
    plan-correct-list (c ∷ cs) = cong₂ _∷_ (plan-correct c) (plan-correct-list cs)

    plan-correct-switch true c c′ a b _ = refl
    plan-correct-switch false c c′ a b same with same refl
    plan-correct-switch false true .true a b _ | refl = plan-correct a
    plan-correct-switch false false .false a b _ | refl = plan-correct b

    plan-correct-items true f as as′ _ = refl
    plan-correct-items false f as as′ same with same refl
    ... | refl = render-items-fixed f as old new
