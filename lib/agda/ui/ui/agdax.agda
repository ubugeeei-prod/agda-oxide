{-# OPTIONS --safe --without-K #-}

-- agdax: a JSX-like surface for views, written with Agda's mixfix
-- operators and instance arguments.
--
--   ⟨ div ∣ class ≔ "counter" ⟩
--     ⟨ p ⟩ text "Count: " ∙ show count ⟨/ p ⟩ ∙
--     ⟨ button ∣ on click ⇒ increment ⟩ text "+" ⟨/ button ⟩
--   ⟨/ div ⟩
--
-- An element is a closed operator, so its children need no parentheses.
-- The closing tag is a constructor of `Close t` for the opening tag `t`, so
-- a mismatched closing tag is a type error, and a void element such as
-- `input` has no closing tag and is written `⟨ input ∣ … /⟩`. The children
-- and the attribute list accept a single item or a list built with `_∙_`
-- and `_&_`.
module ui.agdax where

open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_×_; _,_; fst; snd)
open import signals.graph using (Ctx; Graph; Env; _∋_; Write)
open import ui.html using
  ( Tag; Kind; _⊑_; produces; Content; void; holds; content; Attr; Event
  ; Close; inside; Holds; holding; holds-inside; Void; input-void
  )
open import ui.view using
  (Mode; live; Prop; static; bound; Handler; on; View; element; Kids; none; kids)

module _ {Γ : Ctx} {G : Graph Γ} where

  -- One entry of an element's attribute list: an attribute or a handler.
  data Field (m : Mode) (t : Tag) : Set₁ where
    attribute : Prop G m t → Field m t
    handler : Handler G t → Field m t

  infix 6 _≔_ _⇐_
  infix 6 on_⇒_

  -- A fixed attribute value.
  _≔_ : ∀ {m t A} → Attr t A → A → Field m t
  k ≔ v = attribute (static k v)

  -- An attribute bound to a signal node.
  _⇐_ : ∀ {t A} → Attr t A → Γ ∋ A → Field live t
  k ⇐ x = attribute (bound k x)

  on_⇒_ : ∀ {m t P} → Event t P → (P → Env Γ → List (Write G)) → Field m t
  on e ⇒ h = handler (on e h)

  split : ∀ {m t} → List (Field m t) → List (Prop G m t) × List (Handler G t)
  split [] = [] , []
  split (attribute p ∷ fs) = p ∷ fst (split fs) , snd (split fs)
  split (handler h ∷ fs) = fst (split fs) , h ∷ snd (split fs)

  -- What an element's attribute position accepts: one field or a list.
  record Fields (m : Mode) (t : Tag) (X : Set₁) : Set₁ where
    field
      fields : X → List (Field m t)

  instance
    one-field : ∀ {m t} → Fields m t (Field m t)
    one-field = record { fields = λ f → f ∷ [] }

    field-list : ∀ {m t} → Fields m t (List (Field m t))
    field-list = record { fields = λ fs → fs }

  infixr 5 _&_

  _&_ : ∀ {m t} → Field m t → ∀ {X} ⦃ _ : Fields m t X ⦄ → X → List (Field m t)
  _&_ f ⦃ c ⦄ x = f ∷ Fields.fields c x

  -- What an element's child position accepts: one view or a list.
  record Children (m : Mode) (k : Kind) (X : Set₁) : Set₁ where
    field
      children : X → List (View G m k)

  instance
    one-child : ∀ {m k} → Children m k (View G m k)
    one-child = record { children = λ v → v ∷ [] }

    child-list : ∀ {m k} → Children m k (List (View G m k))
    child-list = record { children = λ vs → vs }

  infixr 5 _∙_

  _∙_ : ∀ {m k} → View G m k → ∀ {X} ⦃ _ : Children m k X ⦄ → X →
    List (View G m k)
  _∙_ v ⦃ c ⦄ x = v ∷ Children.children c x

  kids-of : ∀ {m t} → Close t → List (View G m (inside t)) →
    Kids G m (content t)
  kids-of c vs = place (holds-inside c) vs
    where
    place : ∀ {m c′ k} → Holds c′ k → List (View G m k) → Kids G m c′
    place holding vs = kids vs

  infix 4 ⟨_∣_⟩_⟨/_⟩ ⟨_⟩_⟨/_⟩ ⟨_∣_/⟩

  -- An element with children and a closing tag.
  ⟨_∣_⟩_⟨/_⟩ : ∀ {m k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ →
    ∀ {F} ⦃ _ : Fields m t F ⦄ → F →
    ∀ {X} ⦃ _ : Children m (inside t) X ⦄ → X → Close t → View G m k
  ⟨_∣_⟩_⟨/_⟩ t ⦃ w ⦄ ⦃ fs ⦄ f ⦃ ch ⦄ x c =
    element t (fst (split (Fields.fields fs f))) (snd (split (Fields.fields fs f)))
      (kids-of c (Children.children ch x))

  -- An element without attributes or handlers.
  ⟨_⟩_⟨/_⟩ : ∀ {m k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ →
    ∀ {X} ⦃ _ : Children m (inside t) X ⦄ → X → Close t → View G m k
  ⟨_⟩_⟨/_⟩ t ⦃ w ⦄ ⦃ ch ⦄ x c = element t [] [] (kids-of c (Children.children ch x))

  -- A void element.
  ⟨_∣_/⟩ : ∀ {m k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ ⦃ _ : Void t ⦄ →
    ∀ {F} ⦃ _ : Fields m t F ⦄ → F → View G m k
  ⟨_∣_/⟩ t ⦃ w ⦄ ⦃ v ⦄ ⦃ fs ⦄ f =
    element t (fst (split (Fields.fields fs f))) (snd (split (Fields.fields fs f)))
      (empty v)
    where
    empty : ∀ {m t} → Void t → Kids G m (content t)
    empty input-void = none
