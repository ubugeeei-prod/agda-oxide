{-# OPTIONS --safe --without-K --erasure #-}

-- First render, hydration and streaming with a host that answers tasks.
module ui.ssr_render (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no)
open import prelude.either using (Either; left; right)
open import prelude.equality using (_≡_; refl; cong)
open import prelude.list using (List; []; _∷_; _++_)
open import prelude.maybe using (Maybe)
open import prelude.logic using (tt; _×_; _,_; ⊥-elim)
open import prelude.nat using (ℕ; zero; suc; _+_)
open import prelude.string using (String)
open import ui.availability using
  ( Availability; ready; mayWait; _⊔_; never; ErrorName; rejected; network; remote
  ; same-name; client
  )
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (tag-name; attr-name; encode)
open import ui.core Backend using
  ( Prog; return; step; new-cell; read-backend; await-task; Signal; observe; constant
  ; map; combine; async; View; text; show; element; void; switch; each; suspense; catch
  ; island; nested; for; Children; Props; attr; []; _∷_; Component; Client; Server; Task
  ; Remote; fail-task; fetch-text; call-remote-task; wait; task; attempt-task
  )

-- Every cell reference stands for the cell's initial value.
Id : Set → Set
Id A = A

-- A failure: the name of its error and a message.
record Fault : Set where
  constructor fault
  field
    name : ErrorName
    message : String

data Status (A : Set) : Set where
  waiting : Status A
  value : A → Status A
  -- A task the value depends on failed.
  failed : Fault → Status A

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
map-status f (failed e) = failed e

-- Continue with the value of a status. A failure is final, and waiting
-- waits.
bind-status : ∀ {A B} → Status A → (A → Status B) → Status B
bind-status waiting k = waiting
bind-status (value x) k = k x
bind-status (failed e) k = failed e

map-avail : ∀ p {A B} → (A → B) → Avail p A → Avail p B
map-avail ready f x = f x
map-avail mayWait f s = map-status f s

pair-status : ∀ {A B} → Status A → Status B → Status (A × B)
-- A pair fails when a part fails, even while the other part waits.
pair-status (value x) (value y) = value (x , y)
pair-status (failed e) _ = failed e
pair-status (value _) (failed e) = failed e
pair-status waiting (failed e) = failed e
pair-status waiting waiting = waiting
pair-status waiting (value _) = waiting
pair-status (value _) waiting = waiting

both : ∀ p q {A B} → Avail p A → Avail q B → Avail (p ⊔ q) (A × B)
both ready q x y = map-avail q (x ,_) y
both mayWait q x y = pair-status x (status q y)

uncurried : ∀ {A B C : Set} → (A → B → C) → A × B → C
uncurried f (x , y) = f x y

------------------------------------------------------------------------
-- The first render

current : ∀ {p} {@0 ε} {A} → Signal Id p ε A → Avail p A
current (observe x) = x
current (constant x) = x
current {p} (map f s) = map-avail p f (current s)
current (combine {p} {q} f s t) =
  map-avail (p ⊔ q) (uncurried f) (both p q (current s) (current t))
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
listed (failed _) = []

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
pick a b (failed _) = choose true a b

settle fallback (value ns) = ns
settle fallback waiting = render fallback
-- The first render never fails (`stream-first`, `stream-named`).
settle fallback (failed _) = render fallback

------------------------------------------------------------------------
-- Server pages

-- How the host answers a task the server awaits: with its result, a
-- failure, or not yet.
Host : Set₁
Host = ∀ {@0 φ} {A} → Task φ A → Status A

-- Run a server page's setup against the backend, then render it. A page
-- that awaits a failed task fails.
serve : ∀ {@0 ε k} → Backend → Host → Server Id (View Id ready ε k) →
  Status (List Node)
serve db host (return v) = value (render v)
serve db host (step (read-backend f) k) = serve db host (k (f db))
serve db host (step (await-task t) k) = bind-status (host t) (λ x → serve db host (k x))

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

------------------------------------------------------------------------
-- Streaming: the render once the host answers tasks

-- The server streams a page as its host answers tasks. An asynchronous
-- signal takes the host's answer for its task. A Suspense boundary shows
-- its content once that has answered and its fallback while it waits, and
-- passes a failure on to the nearest error boundary, which then shows its
-- fallback. A failure can come from inside a Suspense boundary, so every
-- view streams to a status, whatever its availability.
module _ (host : Host) where

  outcome : ∀ {p} {@0 ε} {A} → Signal Id p ε A → Status A
  outcome (observe x) = value x
  outcome (constant x) = value x
  outcome (map f s) = map-status f (outcome s)
  outcome (combine f s t) = map-status (uncurried f) (pair-status (outcome s) (outcome t))
  outcome (async s t) = bind-status (outcome s) (λ x → host (t x))

  stream-props : ∀ {p} {@0 ε} {t} → Props Id p ε t → Status (List Attribute)
  stream-props [] = value []
  stream-props (attr k s ∷ ps) =
    map-status (attribute (attr-name k))
      (pair-status (map-status (encode k) (outcome s)) (stream-props ps))

  stream : ∀ {p} {@0 ε k} → View Id p ε k → Status (List Node)
  stream-setup : ∀ {p} {@0 ε k} → Client Id (View Id p ε k) → Status (List Node)
  stream-children : ∀ {p} {@0 ε k} → Children Id p ε k → Status (List Node)
  stream-items : ∀ {q} {@0 φ k} {A} → (A → View Id q φ k) → List A → Status (List Node)
  stream-choose : ∀ {q r} {@0 φ ψ k} → Bool → View Id q φ k → View Id r ψ k →
    Status (List Node)
  stream-pick : ∀ {q r} {@0 φ ψ k} → View Id q φ k → View Id r ψ k → Status Bool →
    Status (List Node)
  -- A Suspense boundary waits with its fallback and passes a failure on.
  stream-settle : ∀ {@0 ε k} → View Id ready ε k → Status (List Node) → Status (List Node)
  -- An error boundary shows its fallback when its content failed.
  recover : ∀ {@0 k} → View Id ready never k → Status (List Node) → Status (List Node)

  stream (text s) = value (text-node s)
  stream (show s) = map-status text-node (outcome s)
  stream (element t ps _ cs) =
    map-status (element-node (tag-name t)) (pair-status (stream-props ps) (stream-children cs))
  stream (void t ps _) = map-status (void-node (tag-name t)) (stream-props ps)
  stream (switch c a b) = map-status second (pair-status (outcome c) (stream-pick a b (outcome c)))
  stream (each s f) =
    map-status second (pair-status (outcome s) (stream-items f (listed (outcome s))))
  stream (for _ _ s f) =
    map-status second (pair-status (outcome s) (stream-items f (listed (outcome s))))
  stream (suspense fallback content) = stream-settle fallback (stream content)
  stream (catch fallback content) = recover fallback (stream content)
  stream (island c) = stream-setup c
  stream (nested c) = stream-setup c

  stream-setup (return v) = stream v
  stream-setup (step (new-cell x) k) = stream-setup (k x)

  stream-children [] = value []
  stream-children (v ∷ cs) =
    map-status concatenate (pair-status (stream v) (stream-children cs))

  stream-items f [] = value []
  stream-items f (x ∷ xs) =
    map-status concatenate (pair-status (stream (f x)) (stream-items f xs))

  stream-choose true a b = stream a
  stream-choose false a b = stream b

  stream-pick a b (value β) = stream-choose β a b
  stream-pick a b waiting = stream-choose true a b
  stream-pick a b (failed _) = stream-choose true a b

  stream-settle fallback (value ns) = value ns
  stream-settle fallback waiting = stream fallback
  stream-settle fallback (failed e) = failed e

  recover fallback (failed _) = stream fallback
  recover fallback waiting = waiting
  recover fallback (value ns) = value ns

  -- A page streamed after its setup has run against the backend.
  stream-page : ∀ {@0 ε k} → Backend → Server Id (View Id ready ε k) → Status (List Node)
  stream-page db (return v) = stream v
  stream-page db (step (read-backend f) k) = stream-page db (k (f db))
  stream-page db (step (await-task t) k) = bind-status (host t) (λ x → stream-page db (k x))

-- A handled task: a failure named `e` becomes `left message`.
attempt : ∀ {A : Set} → ErrorName → Status A → Status (Either String A)
attempt e waiting = waiting
attempt e (value x) = value (right x)
attempt e (failed f) with same-name (Fault.name f) e
... | yes _ = value (left (Fault.message f))
... | no _ = failed f

-- Run a task: fetch through `net`, whose failure is a `network` error; a
-- task that calls `failed` fails with `rejected`; and a server function
-- fails with `remote`, since this host reaches no server.
run-task : (String → Status String) → ∀ {@0 φ} {A} → Prog Id (task φ) A → Status A
run-task net (return x) = value x
run-task net (step (fail-task m) k) = failed (fault rejected m)
run-task net (step (fetch-text url) k) = fetched (net url)
  where
  fetched : Status String → Status _
  fetched waiting = waiting
  fetched (value body) = run-task net (k body)
  fetched (failed e) = failed (fault network (Fault.message e))
run-task net (step (call-remote-task f x) k) = failed (fault remote (Remote.name f))
run-task net (step (wait _) k) = run-task net (k tt)
run-task net (step (attempt-task e _ t) k) =
  bind-status (attempt e (run-task net t)) (λ r → run-task net (k r))

-- A host that runs tasks with `run-task`.
fetching : (String → Status String) → Host
fetching net t = run-task net t

------------------------------------------------------------------------
-- Error boundaries and Suspense in the stream

module _ (host : Host) where

  -- An error boundary whose content failed shows its fallback ...
  catch-fallback : ∀ {p} {@0 ε k} (f : View Id ready never k) (c : View Id p ε k) {e} →
    stream host c ≡ failed e → stream host (catch f c) ≡ stream host f
  catch-fallback f c failure = cong (recover host f) failure

  -- ... and a Suspense boundary passes a failure on to it, while it shows
  -- its own fallback for content that waits.
  suspense-fails : ∀ {@0 ε φ k} (f : View Id ready ε k) (c : View Id mayWait φ k) {e} →
    stream host c ≡ failed e → stream host (suspense f c) ≡ failed e
  suspense-fails f c failure = cong (stream-settle host f) failure

  suspense-waits : ∀ {@0 ε φ k} (f : View Id ready ε k) (c : View Id mayWait φ k) →
    stream host c ≡ waiting → stream host (suspense f c) ≡ stream host f
  suspense-waits f c pending = cong (stream-settle host f) pending
