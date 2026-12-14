{-# OPTIONS --safe --without-K --erasure #-}

-- Server rendering and hydration of `ui.core` components.
--
-- The first render interprets a component with every cell reference
-- standing for its initial value. A ready view renders to a tree, while a
-- view that may wait renders to a status, so the type of `render` itself
-- states that a ready view never waits; `suspense` turns a waiting
-- content into its fallback. On the first load every asynchronous signal
-- is waiting, as the client sees it before any result arrives.
--
-- A server page runs its setup against the backend and renders its client
-- islands with the same first render. Hydration adopts the server's tree
-- when it equals the client's first render. `hydration-correct` shows
-- that hydrating the server's output gives the same tree as mounting on
-- the client, without creating a node.
module ui.ssr (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no)
open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.maybe using (Maybe)
open import prelude.logic using (_×_; _,_; ⊥-elim)
open import prelude.nat using (ℕ; zero; suc; _+_)
open import prelude.string using (String)
open import ui.availability using (Availability; ready; mayWait; _⊔_; server; client)
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (Kind; tag-name; attr-name; encode)
open import ui.core Backend using
  ( Prog; return; step; Op; new-cell; read-backend; await-task; Signal
  ; observe; constant; map; combine; async; View; text; show; element; void
  ; switch; each; suspense; catch; island; nested; for; Children; Props; Prop; attr; []; _∷_
  ; Component; Client; Server; Task
  )

-- Every cell reference stands for the cell's initial value.
Id : Set → Set
Id A = A

data Status (A : Set) : Set where
  waiting : Status A
  value : A → Status A

-- What a value of an availability renders to.
Avail : Availability → Set → Set
Avail ready A = A
Avail mayWait A = Status A

------------------------------------------------------------------------
-- Statuses

status : ∀ p {A} → Avail p A → Status A
status ready x = value x
status mayWait s = s

map-status : ∀ {A B} → (A → B) → Status A → Status B
map-status f waiting = waiting
map-status f (value x) = value (f x)

map-avail : ∀ p {A B} → (A → B) → Avail p A → Avail p B
map-avail ready f x = f x
map-avail mayWait f s = map-status f s

pair-status : ∀ {A B} → Status A → Status B → Status (A × B)
pair-status (value x) (value y) = value (x , y)
pair-status waiting _ = waiting
pair-status (value _) waiting = waiting

both : ∀ p q {A B} → Avail p A → Avail q B → Avail (p ⊔ q) (A × B)
both ready q x y = map-avail q (x ,_) y
both mayWait q x y = pair-status x (status q y)

------------------------------------------------------------------------
-- The first render

current : ∀ {p} {@0 ε} {A} → Signal Id p ε A → Avail p A
current (observe x) = x
current (constant x) = x
current {p} (map f s) = map-avail p f (current s)
current (combine {p} {q} f s t) =
  map-avail (p ⊔ q) (λ { (x , y) → f x y }) (both p q (current s) (current t))
-- On the first load no result has arrived.
current (async _ _) = waiting

------------------------------------------------------------------------
-- The pieces of a render

-- Each step of the render is a named function, so that a compiled template
-- (`ui.compile`) assembles its output from the same functions.

text-node : String → List Node
text-node s = ui.dom.text s ∷ []

element-node : String → List Attribute × List Node → List Node
element-node n (as , ns) = ui.dom.element n as ns ∷ []

void-node : String → List Attribute → List Node
void-node n as = ui.dom.element n as [] ∷ []

attribute : String → Maybe String × List Attribute → List Attribute
attribute n (v , rest) = (n , v) ∷ rest

concatenate : List Node × List Node → List Node
concatenate (ns , ms) = ns ++ ms

second : ∀ {A B : Set} → A × B → B
second (_ , y) = y

-- A list that is still waiting shows no item.
listed : ∀ {A} → Status (List A) → List A
listed (value xs) = xs
listed waiting = []

-- A branch of a switch, seen at the availability of the whole switch.
widen-left : ∀ q r {A} → Avail q A → Avail (q ⊔ r) A
widen-left ready ready x = x
widen-left ready mayWait x = value x
widen-left mayWait r s = s

widen-right : ∀ q r {A} → Avail r A → Avail (q ⊔ r) A
widen-right ready r x = x
widen-right mayWait ready x = value x
widen-right mayWait mayWait s = s

props : ∀ {p} {@0 ε} {t} → Props Id p ε t → Avail p (List Attribute)
props [] = []
props (_∷_ {p} {q} (attr k s) ps) =
  map-avail (p ⊔ q) (attribute (attr-name k))
    (both p q (map-avail p (encode k) (current s)) (props ps))

render : ∀ {p} {@0 ε k} → View Id p ε k → Avail p (List Node)
-- Client setup with every cell at its initial value, then the render.
render-setup : ∀ {p} {@0 ε k} → Client Id (View Id p ε k) → Avail p (List Node)
children : ∀ {p} {@0 ε k} → Children Id p ε k → Avail p (List Node)
items : ∀ {q} {@0 φ k} {A} → (A → View Id q φ k) → List A → Avail q (List Node)
choose : ∀ {q r} {@0 φ ψ k} → Bool → View Id q φ k → View Id r ψ k →
  Avail (q ⊔ r) (List Node)
-- The branch a switch shows; a condition that waits shows the first.
pick : ∀ {q r} {@0 φ ψ k} → View Id q φ k → View Id r ψ k → Status Bool →
  Avail (q ⊔ r) (List Node)
-- A Suspense boundary shows its fallback while its content waits.
settle : ∀ {@0 ε k} → View Id ready ε k → Status (List Node) → List Node

render (text s) = text-node s
render {p} (show s) = map-avail p text-node (current s)
render (element {p} {q} t ps _ cs) =
  map-avail (p ⊔ q) (element-node (tag-name t)) (both p q (props ps) (children cs))
render {p} (void t ps _) = map-avail p (void-node (tag-name t)) (props ps)
render (switch {p} {q} {r} c a b) =
  map-avail (p ⊔ (q ⊔ r)) second
    (both p (q ⊔ r) (current c) (pick a b (status p (current c))))
render (each {p} {q} s f) =
  map-avail (p ⊔ q) second
    (both p q (current s) (items f (listed (status p (current s)))))
-- A keyed list renders its items in order, as `each` does.
render (for {p} {q} _ _ s f) =
  map-avail (p ⊔ q) second
    (both p q (current s) (items f (listed (status p (current s)))))
render (suspense fallback content) = settle fallback (status mayWait (render content))
-- The first render never fails: no task has run.
render (catch _ content) = render content
render (island c) = render-setup c
render (nested c) = render-setup c

render-setup (return v) = render v
render-setup (step (new-cell x) k) = render-setup (k x)

children [] = []
children (_∷_ {p} {q} v cs) =
  map-avail (p ⊔ q) concatenate (both p q (render v) (children cs))

items {ready} f [] = []
items {mayWait} f [] = value []
items {ready} f (x ∷ xs) = render (f x) ++ items f xs
items {mayWait} f (x ∷ xs) =
  map-status concatenate (pair-status (render (f x)) (items f xs))

choose {q} {r} true a b = widen-left q r (render a)
choose {q} {r} false a b = widen-right q r (render b)

pick a b (value β) = choose β a b
pick a b waiting = choose true a b

settle fallback (value ns) = ns
settle fallback waiting = render fallback

------------------------------------------------------------------------
-- Server pages

-- How the host answers a task the server awaits.
Host : Set₁
Host = ∀ {A} → Task A → Status A

-- Run a server page's setup against the backend, then render it.
serve : ∀ {@0 ε k} → Backend → Host → Server Id (View Id ready ε k) →
  Status (List Node)
serve db host (return v) = value (render v)
serve db host (step (read-backend f) k) = serve db host (k (f db))
serve db host (step (await-task {A} t) k) = continue (host t)
  where
  continue : Status A → Status (List Node)
  continue waiting = waiting
  continue (value x) = serve db host (k x)

-- The client's first render of a component.
first-render : ∀ {p} {@0 ε k} → Component client p ε k → Avail p (List Node)
first-render c = render-setup c

-- The server renders a client island exactly as the client's first render
-- does: client setup cannot read the backend, so nothing about the server
-- can make the two differ.
island-agrees : ∀ {@0 ε k} (c : Component client ready ε k) →
  render {k = k} (island c) ≡ first-render c
island-agrees c = refl

------------------------------------------------------------------------
-- Hydration

record Mounted : Set where
  constructor mounted
  field
    tree : List Node
    -- How many nodes the client created.
    created : ℕ

size : List Node → ℕ
size [] = zero
size (ui.dom.text _ ∷ ns) = suc (size ns)
size (ui.dom.element _ _ ms ∷ ns) = suc (size ms + size ns)

mount : ∀ {@0 ε k} → Component client ready ε k → Mounted
mount c = mounted (first-render c) (size (first-render c))

-- Adopt the server's tree when it is the expected one; otherwise mount.
adopt : ∀ {@0 ε k} (dom : List Node) (c : Component client ready ε k) →
  Dec (dom ≡ first-render c) → Mounted
adopt dom c (yes _) = mounted dom zero
adopt dom c (no _) = mount c

hydrate : ∀ {@0 ε k} → List Node → Component client ready ε k → Mounted
hydrate dom c = adopt dom c (dom ≟ⁿˢ first-render c)

-- `hydrate (ssr m) m ≈ mount m`: hydrating the server's tree gives the
-- tree a client mount builds, and creates no node.
hydration-correct : ∀ {@0 ε k} (c : Component client ready ε k) →
  (Mounted.tree (hydrate (render {k = k} (island c)) c) ≡ Mounted.tree (mount c)) ×
  (Mounted.created (hydrate (render {k = k} (island c)) c) ≡ zero)
hydration-correct c = adopted (first-render c ≟ⁿˢ first-render c)
  where
  adopted : (d : Dec (first-render c ≡ first-render c)) →
    (Mounted.tree (adopt (first-render c) c d) ≡ Mounted.tree (mount c)) ×
    (Mounted.created (adopt (first-render c) c d) ≡ zero)
  adopted (yes _) = refl , refl
  adopted (no ne) = ⊥-elim (ne refl)
