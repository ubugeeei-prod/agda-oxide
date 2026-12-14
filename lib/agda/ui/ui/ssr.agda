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
--
-- A task may fail with a named error. The server streams a page once its
-- host answers tasks: `stream` shows a Suspense boundary's content when
-- its tasks have answered, the fallback while they wait, and the fallback
-- of the nearest error boundary when one failed. `stream-first` shows that
-- the first render is the stream before any task answers, `stream-named`
-- that every failure carries a name the host gave, and `never-fails` that
-- a view whose fault index is `never` never fails, so `catch` never does.
module ui.ssr (Backend : Set) where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no)
open import prelude.either using (Either; left; right)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import prelude.list using (List; []; _∷_; _++_; _∈_)
open import prelude.maybe using (Maybe)
open import prelude.logic using (⊤; tt; _×_; _,_; ⊥-elim)
open import prelude.nat using (ℕ; zero; suc; _+_)
open import prelude.string using (String)
open import ui.availability using
  ( Availability; ready; mayWait; _⊔_; Faults; never; _∪_; ErrorName; rejected
  ; network; remote; _∈ᶠ_; ∈-left; ∈-right; ∉-never; _∖_; ∖-keeps; same-name
  ; server; client
  )
open import ui.dom using (Node; Attribute; _≟ⁿˢ_)
open import ui.html using (Kind; tag-name; attr-name; encode)
open import ui.core Backend using
  ( Prog; return; step; Op; new-cell; read-backend; await-task; Signal
  ; observe; constant; map; combine; async; View; text; show; element; void
  ; switch; each; suspense; catch; island; nested; for; Children; Props; Prop; attr; []; _∷_
  ; Component; Client; Server; Task; Remote; fail-task; fetch-text
  ; call-remote-task; wait; task; attempt-task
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

------------------------------------------------------------------------
-- Named errors

-- Every failure of a status has a name in `E`.
Named : ∀ {A} → List ErrorName → Status A → Set
Named E waiting = ⊤
Named E (value _) = ⊤
Named E (failed e) = Fault.name e ∈ E

named-map : ∀ {A B} E (f : A → B) (s : Status A) → Named E s → Named E (map-status f s)
named-map E f waiting n = n
named-map E f (value _) n = n
named-map E f (failed _) n = n

named-pair : ∀ {A B} E (x : Status A) (y : Status B) → Named E x → Named E y →
  Named E (pair-status x y)
named-pair E (value _) (value _) _ _ = tt
named-pair E (failed _) _ n _ = n
named-pair E (value _) (failed _) _ n = n
named-pair E waiting (failed _) _ n = n
named-pair E waiting waiting _ _ = tt
named-pair E waiting (value _) _ _ = tt
named-pair E (value _) waiting _ _ = tt

-- If the host fails tasks only with errors named in `E`, every failure of
-- the stream is named in `E`: an error boundary sees only the errors of
-- the tasks below it.
module _ (host : Host) (E : List ErrorName)
  (answers : ∀ {@0 φ} {A} (t : Task φ A) → Named E (host t))
  where

  outcome-named : ∀ {p} {@0 ε} {A} (s : Signal Id p ε A) → Named E (outcome host s)
  outcome-named (observe x) = tt
  outcome-named (constant x) = tt
  outcome-named (map f s) = named-map E f (outcome host s) (outcome-named s)
  outcome-named (combine f s t) =
    named-map E (uncurried f) _ (named-pair E (outcome host s) (outcome host t)
      (outcome-named s) (outcome-named t))
  outcome-named (async {φ = φ} s t) = answered (outcome host s) (outcome-named s)
    where
    answered : ∀ x → Named E x → Named E (bind-status x (λ y → host (t y)))
    answered waiting _ = tt
    answered (value y) _ = answers {φ = φ} (t y)
    answered (failed _) n = n

  props-named : ∀ {p} {@0 ε} {t} (ps : Props Id p ε t) → Named E (stream-props host ps)
  props-named [] = tt
  props-named (attr k s ∷ ps) =
    named-map E (attribute (attr-name k)) _
      (named-pair E (map-status (encode k) (outcome host s)) (stream-props host ps)
        (named-map E (encode k) (outcome host s) (outcome-named s)) (props-named ps))

  stream-named : ∀ {p} {@0 ε k} (v : View Id p ε k) → Named E (stream host v)
  setup-named : ∀ {p} {@0 ε k} (c : Client Id (View Id p ε k)) → Named E (stream-setup host c)
  children-named : ∀ {p} {@0 ε k} (cs : Children Id p ε k) →
    Named E (stream-children host cs)
  items-named : ∀ {q} {@0 φ k} {A} (f : A → View Id q φ k) (xs : List A) →
    Named E (stream-items host f xs)
  pick-named : ∀ {q r} {@0 φ ψ k} (a : View Id q φ k) (b : View Id r ψ k) (x : Status Bool) →
    Named E (stream-pick host a b x)

  stream-named (text s) = tt
  stream-named (show s) = named-map E text-node (outcome host s) (outcome-named s)
  stream-named (element t ps _ cs) =
    named-map E (element-node (tag-name t)) _
      (named-pair E (stream-props host ps) (stream-children host cs) (props-named ps)
        (children-named cs))
  stream-named (void t ps _) =
    named-map E (void-node (tag-name t)) (stream-props host ps) (props-named ps)
  stream-named (switch c a b) =
    named-map E second _
      (named-pair E (outcome host c) (stream-pick host a b (outcome host c))
        (outcome-named c) (pick-named a b (outcome host c)))
  stream-named (each s f) =
    named-map E second _
      (named-pair E (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-named s) (items-named f (listed (outcome host s))))
  stream-named (for _ _ s f) =
    named-map E second _
      (named-pair E (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-named s) (items-named f (listed (outcome host s))))
  stream-named (suspense f c) = settled (stream host c) (stream-named c)
    where
    settled : ∀ x → Named E x → Named E (stream-settle host f x)
    settled waiting _ = stream-named f
    settled (value _) _ = tt
    settled (failed _) n = n
  stream-named (catch f c) = recovered (stream host c)
    where
    recovered : ∀ x → Named E (recover host f x)
    recovered waiting = tt
    recovered (value _) = tt
    recovered (failed _) = stream-named f
  stream-named (island c) = setup-named c
  stream-named (nested c) = setup-named c

  setup-named (return v) = stream-named v
  setup-named (step (new-cell x) k) = setup-named (k x)

  children-named [] = tt
  children-named (v ∷ cs) =
    named-map E concatenate _
      (named-pair E (stream host v) (stream-children host cs) (stream-named v)
        (children-named cs))

  items-named f [] = tt
  items-named f (x ∷ xs) =
    named-map E concatenate _
      (named-pair E (stream host (f x)) (stream-items host f xs) (stream-named (f x))
        (items-named f xs))

  pick-named a b (value true) = stream-named a
  pick-named a b (value false) = stream-named b
  pick-named a b waiting = stream-named a
  pick-named a b (failed _) = stream-named a

------------------------------------------------------------------------
-- The first render is the stream before any task answers

-- A host that has answered nothing yet.
quiet : Host
quiet _ = waiting

-- With nothing answered, nothing fails.
quiet-named : ∀ {@0 φ} {A} (t : Task φ A) → Named [] (quiet t)
quiet-named _ = tt

status-map : ∀ p {A B} (f : A → B) (x : Avail p A) →
  status p (map-avail p f x) ≡ map-status f (status p x)
status-map ready f x = refl
status-map mayWait f x = refl

status-both : ∀ p q {A B} (x : Avail p A) (y : Avail q B) →
  status (p ⊔ q) (both p q x y) ≡ pair-status (status p x) (status q y)
status-both ready q x y = trans (status-map q (x ,_) y) (paired (status q y))
  where
  paired : ∀ s → map-status (x ,_) s ≡ pair-status (value x) s
  paired waiting = refl
  paired (value _) = refl
  paired (failed _) = refl
status-both mayWait q x y = refl

status-map-both : ∀ p q {A B C} (f : A × B → C) (x : Avail p A) (y : Avail q B) →
  status (p ⊔ q) (map-avail (p ⊔ q) f (both p q x y)) ≡
    map-status f (pair-status (status p x) (status q y))
status-map-both p q f x y =
  trans (status-map (p ⊔ q) f (both p q x y)) (cong (map-status f) (status-both p q x y))

status-widen-left : ∀ q r {A} (x : Avail q A) → status (q ⊔ r) (widen-left q r x) ≡ status q x
status-widen-left ready ready x = refl
status-widen-left ready mayWait x = refl
status-widen-left mayWait r s = refl

status-widen-right : ∀ q r {A} (x : Avail r A) → status (q ⊔ r) (widen-right q r x) ≡ status r x
status-widen-right ready r x = refl
status-widen-right mayWait ready x = refl
status-widen-right mayWait mayWait s = refl

first-outcome : ∀ {p} {@0 ε} {A} (s : Signal Id p ε A) → outcome quiet s ≡ status p (current s)
first-outcome (observe x) = refl
first-outcome (constant x) = refl
first-outcome {p} (map f s) =
  trans (cong (map-status f) (first-outcome s)) (sym (status-map p f (current s)))
first-outcome (combine {p} {q} f s t) =
  trans (cong₂ (λ x y → map-status (uncurried f) (pair-status x y)) (first-outcome s)
      (first-outcome t))
    (sym (status-map-both p q (uncurried f) (current s) (current t)))
first-outcome (async s t) =
  answered (outcome quiet s) (outcome-named quiet [] quiet-named s)
  where
  answered : ∀ x → Named [] x → bind-status x (λ y → quiet (t y)) ≡ waiting
  answered waiting _ = refl
  answered (value _) _ = refl
  answered (failed _) ()

first-props : ∀ {p} {@0 ε} {t} (ps : Props Id p ε t) →
  stream-props quiet ps ≡ status p (props ps)
first-props [] = refl
first-props (_∷_ {p} {q} (attr k s) ps) =
  trans
    (cong₂ (λ x y → map-status (attribute (attr-name k)) (pair-status (map-status (encode k) x) y))
      (first-outcome s) (first-props ps))
    (sym (trans (status-map-both p q (attribute (attr-name k)) (map-avail p (encode k) (current s))
        (props ps))
      (cong (λ x → map-status (attribute (attr-name k)) (pair-status x (status q (props ps))))
        (status-map p (encode k) (current s)))))

-- The first render is the stream with nothing answered.
stream-first : ∀ {p} {@0 ε k} (v : View Id p ε k) → stream quiet v ≡ status p (render v)
first-setup : ∀ {p} {@0 ε k} (c : Client Id (View Id p ε k)) →
  stream-setup quiet c ≡ status p (render-setup c)
first-children : ∀ {p} {@0 ε k} (cs : Children Id p ε k) →
  stream-children quiet cs ≡ status p (children cs)
first-items : ∀ {q} {@0 φ k} {A} (f : A → View Id q φ k) (xs : List A) →
  stream-items quiet f xs ≡ status q (items f xs)
first-choose : ∀ {q r} {@0 φ ψ k} (β : Bool) (a : View Id q φ k) (b : View Id r ψ k) →
  stream-choose quiet β a b ≡ status (q ⊔ r) (choose β a b)
first-pick : ∀ {q r} {@0 φ ψ k} (a : View Id q φ k) (b : View Id r ψ k) (x : Status Bool) →
  stream-pick quiet a b x ≡ status (q ⊔ r) (pick a b x)

stream-first (text s) = refl
stream-first {p} (show s) =
  trans (cong (map-status text-node) (first-outcome s)) (sym (status-map p text-node (current s)))
stream-first (element {p} {q} t ps _ cs) =
  trans
    (cong₂ (λ x y → map-status (element-node (tag-name t)) (pair-status x y))
      (first-props ps) (first-children cs))
    (sym (status-map-both p q (element-node (tag-name t)) (props ps) (children cs)))
stream-first {p} (void t ps _) =
  trans (cong (map-status (void-node (tag-name t))) (first-props ps))
    (sym (status-map p (void-node (tag-name t)) (props ps)))
stream-first (switch {p} {q} {r} c a b) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-pick quiet a b x))) (first-outcome c))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current c)) y))
        (first-pick a b (status p (current c))))
      (sym (status-map-both p (q ⊔ r) second (current c) (pick a b (status p (current c))))))
stream-first (each {p} {q} s f) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-items quiet f (listed x))))
      (first-outcome s))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current s)) y))
        (first-items f (listed (status p (current s)))))
      (sym (status-map-both p q second (current s) (items f (listed (status p (current s)))))))
stream-first (for {p} {q} _ _ s f) =
  trans
    (cong (λ x → map-status second (pair-status x (stream-items quiet f (listed x))))
      (first-outcome s))
    (trans
      (cong (λ y → map-status second (pair-status (status p (current s)) y))
        (first-items f (listed (status p (current s)))))
      (sym (status-map-both p q second (current s) (items f (listed (status p (current s)))))))
stream-first (suspense f c) =
  trans (cong (stream-settle quiet f) (stream-first c))
    (settled (render c) (subst (Named []) (stream-first c) (stream-named quiet [] quiet-named c)))
  where
  settled : ∀ x → Named [] x → stream-settle quiet f x ≡ value (settle f x)
  settled waiting _ = stream-first f
  settled (value _) _ = refl
  settled (failed _) ()
stream-first {p} (catch f c) =
  trans (kept (stream quiet c) (stream-named quiet [] quiet-named c)) (stream-first c)
  where
  kept : ∀ x → Named [] x → recover quiet f x ≡ x
  kept waiting _ = refl
  kept (value _) _ = refl
  kept (failed _) ()
stream-first (island c) = first-setup c
stream-first (nested c) = first-setup c

first-setup (return v) = stream-first v
first-setup (step (new-cell x) k) = first-setup (k x)

first-children [] = refl
first-children (_∷_ {p} {q} v cs) =
  trans
    (cong₂ (λ x y → map-status concatenate (pair-status x y)) (stream-first v) (first-children cs))
    (sym (status-map-both p q concatenate (render v) (children cs)))

first-items {ready} f [] = refl
first-items {mayWait} f [] = refl
first-items {ready} f (x ∷ xs) =
  cong₂ (λ a b → map-status concatenate (pair-status a b)) (stream-first (f x)) (first-items f xs)
first-items {mayWait} f (x ∷ xs) =
  cong₂ (λ a b → map-status concatenate (pair-status a b)) (stream-first (f x)) (first-items f xs)

first-choose {q} {r} true a b = trans (stream-first a) (sym (status-widen-left q r (render a)))
first-choose {q} {r} false a b = trans (stream-first b) (sym (status-widen-right q r (render b)))

first-pick a b (value β) = first-choose β a b
first-pick a b waiting = first-choose true a b
first-pick a b (failed _) = first-choose true a b

-- With nothing answered, a streamed page is the served one.
stream-page-first : ∀ {@0 ε k} (db : Backend) (page : Server Id (View Id ready ε k)) →
  stream-page quiet db page ≡ serve db quiet page
stream-page-first db (return v) = stream-first v
stream-page-first db (step (read-backend f) k) = stream-page-first db (k (f db))
stream-page-first db (step (await-task t) k) = refl

------------------------------------------------------------------------
-- A view fails only with the errors its row names

-- Every failure of a status is named in the error row `φ`.
Within : ∀ {A} → Faults → Status A → Set
Within φ waiting = ⊤
Within φ (value _) = ⊤
Within φ (failed e) = Fault.name e ∈ᶠ φ

-- A host is honest when a task fails only with an error its row names.
Honest : Host → Set₁
Honest host = ∀ {φ A} (t : Task φ A) → Within φ (host t)

quiet-honest : Honest quiet
quiet-honest _ = tt

-- `fetching` is honest: each operation that fails needs its error's name
-- in the row. The proof reads the erased row, so it is erased too, as are
-- the proofs below.
@0 run-task-honest : ∀ net {φ A} (t : Prog Id (task φ) A) → Within φ (run-task net t)
run-task-honest net (return x) = tt
run-task-honest net (step (fail-task ⦃ i ⦄ m) k) = i
run-task-honest net {φ} (step (fetch-text ⦃ i ⦄ url) k) with net url
... | waiting = tt
... | value body = run-task-honest net (k body)
... | failed _ = i
run-task-honest net (step (call-remote-task ⦃ i ⦄ f x) k) = i
run-task-honest net (step (wait _) k) = run-task-honest net (k tt)
run-task-honest net {ψ} (step (attempt-task {φ = φ} e inside t) k) =
  through (run-task net t) (run-task-honest net t)
  where
  through : ∀ x → Within φ x → Within ψ (bind-status (attempt e x) (λ r → run-task net (k r)))
  through waiting _ = tt
  through (value a) _ = run-task-honest net (k (right a))
  through (failed f) w with same-name (Fault.name f) e
  ... | yes _ = run-task-honest net (k (left (Fault.message f)))
  ... | no ne = inside (∖-keeps φ ne w)

@0 fetching-honest : ∀ net → Honest (fetching net)
fetching-honest net t = run-task-honest net t

@0 within-map : ∀ {A B} φ (f : A → B) (s : Status A) → Within φ s → Within φ (map-status f s)
within-map φ f waiting w = w
within-map φ f (value _) w = w
within-map φ f (failed _) w = w

@0 within-pair : ∀ {A B} ε φ (x : Status A) (y : Status B) → Within ε x → Within φ y →
  Within (ε ∪ φ) (pair-status x y)
within-pair ε φ (value _) (value _) _ _ = tt
within-pair ε φ (failed _) _ w _ = ∈-left ε φ w
within-pair ε φ (value _) (failed _) _ w = ∈-right ε φ w
within-pair ε φ waiting (failed _) _ w = ∈-right ε φ w
within-pair ε φ waiting waiting _ _ = tt
within-pair ε φ waiting (value _) _ _ = tt
within-pair ε φ (value _) waiting _ _ = tt

@0 within-both : ∀ {A B} φ (x : Status A) (y : Status B) → Within φ x → Within φ y →
  Within φ (pair-status x y)
within-both φ (value _) (value _) _ _ = tt
within-both φ (failed _) _ w _ = w
within-both φ (value _) (failed _) _ w = w
within-both φ waiting (failed _) _ w = w
within-both φ waiting waiting _ _ = tt
within-both φ waiting (value _) _ _ = tt
within-both φ (value _) waiting _ _ = tt

@0 within-left : ∀ {A} ε φ (x : Status A) → Within ε x → Within (ε ∪ φ) x
within-left ε φ waiting w = w
within-left ε φ (value _) w = w
within-left ε φ (failed _) w = ∈-left ε φ w

@0 within-right : ∀ {A} ε φ (x : Status A) → Within φ x → Within (ε ∪ φ) x
within-right ε φ waiting w = w
within-right ε φ (value _) w = w
within-right ε φ (failed _) w = ∈-right ε φ w

module _ (host : Host) (honest : Honest host) where

  @0 outcome-within : ∀ {p ε A} (s : Signal Id p ε A) → Within ε (outcome host s)
  outcome-within (observe x) = tt
  outcome-within (constant x) = tt
  outcome-within {ε = ε} (map f s) = within-map ε f (outcome host s) (outcome-within s)
  outcome-within (combine {ε = ε} {φ = φ} f s t) =
    within-map (ε ∪ φ) (uncurried f) _
      (within-pair ε φ (outcome host s) (outcome host t) (outcome-within s) (outcome-within t))
  outcome-within (async {ε = ε} {φ = φ} s t) = answered (outcome host s) (outcome-within s)
    where
    answered : ∀ x → Within ε x → Within (φ ∪ ε) (bind-status x (λ y → host (t y)))
    answered waiting _ = tt
    answered (value y) _ = within-left φ ε (host (t y)) (honest {φ = φ} (t y))
    answered (failed _) w = ∈-right φ ε w

  @0 props-within : ∀ {p ε t} (ps : Props Id p ε t) → Within ε (stream-props host ps)
  props-within [] = tt
  props-within (_∷_ {ε = ε} {φ = φ} (attr k s) ps) =
    within-map (ε ∪ φ) (attribute (attr-name k)) _
      (within-pair ε φ (map-status (encode k) (outcome host s)) (stream-props host ps)
        (within-map ε (encode k) (outcome host s) (outcome-within s)) (props-within ps))

  -- With an honest host, a view fails only with an error its row names. So
  -- a view whose row is `never` never fails, and a view typed with the
  -- row `only network` fails only with network errors.
  @0 stream-within : ∀ {p ε k} (v : View Id p ε k) → Within ε (stream host v)
  @0 setup-within : ∀ {p ε k} (c : Client Id (View Id p ε k)) → Within ε (stream-setup host c)
  @0 children-within : ∀ {p ε k} (cs : Children Id p ε k) → Within ε (stream-children host cs)
  @0 items-within : ∀ {q φ k A} (f : A → View Id q φ k) (xs : List A) →
    Within φ (stream-items host f xs)

  stream-within (text s) = tt
  stream-within {ε = ε} (show s) = within-map ε text-node (outcome host s) (outcome-within s)
  stream-within (element {ε = ε} {φ = φ} t ps _ cs) =
    within-map (ε ∪ φ) (element-node (tag-name t)) _
      (within-pair ε φ (stream-props host ps) (stream-children host cs) (props-within ps)
        (children-within cs))
  stream-within {ε = ε} (void t ps _) =
    within-map ε (void-node (tag-name t)) (stream-props host ps) (props-within ps)
  stream-within (switch {ε = ε} {φ = φ} {ψ = ψ} c a b) =
    within-map (ε ∪ φ ∪ ψ) second _
      (within-pair ε (φ ∪ ψ) (outcome host c) (stream-pick host a b (outcome host c))
        (outcome-within c) (picked (outcome host c)))
    where
    picked : ∀ x → Within (φ ∪ ψ) (stream-pick host a b x)
    picked (value true) = within-left φ ψ (stream host a) (stream-within a)
    picked (value false) = within-right φ ψ (stream host b) (stream-within b)
    picked waiting = within-left φ ψ (stream host a) (stream-within a)
    picked (failed _) = within-left φ ψ (stream host a) (stream-within a)
  stream-within (each {ε = ε} {φ = φ} s f) =
    within-map (ε ∪ φ) second _
      (within-pair ε φ (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-within s) (items-within f (listed (outcome host s))))
  stream-within (for {ε = ε} {φ = φ} _ _ s f) =
    within-map (ε ∪ φ) second _
      (within-pair ε φ (outcome host s) (stream-items host f (listed (outcome host s)))
        (outcome-within s) (items-within f (listed (outcome host s))))
  stream-within (suspense {ε = ε} {φ = φ} f c) = settled (stream host c) (stream-within c)
    where
    settled : ∀ x → Within φ x → Within (ε ∪ φ) (stream-settle host f x)
    settled waiting _ = within-left ε φ (stream host f) (stream-within f)
    settled (value _) _ = tt
    settled (failed _) w = ∈-right ε φ w
  stream-within (catch f c) = recovered (stream host c)
    where
    recovered : ∀ x → Within never (recover host f x)
    recovered waiting = tt
    recovered (value _) = tt
    recovered (failed _) = stream-within f
  stream-within (island c) = setup-within c
  stream-within (nested c) = setup-within c

  setup-within (return v) = stream-within v
  setup-within (step (new-cell x) k) = setup-within (k x)

  children-within [] = tt
  children-within (_∷_ {ε = ε} {φ = φ} v cs) =
    within-map (ε ∪ φ) concatenate _
      (within-pair ε φ (stream host v) (stream-children host cs) (stream-within v)
        (children-within cs))

  items-within f [] = tt
  items-within {φ = φ} f (x ∷ xs) =
    within-map φ concatenate _
      (within-both φ (stream host (f x)) (stream-items host f xs) (stream-within (f x))
        (items-within f xs))

  -- A status within `never` is not a failure.
  @0 within-never : ∀ {A} (x : Status A) → Within never x → Named [] x
  within-never waiting _ = tt
  within-never (value _) _ = tt
  within-never (failed _) w = ∉-never w

  -- A view whose row is `never` never fails ...
  @0 never-fails : ∀ {p k} (v : View Id p never k) → Named [] (stream host v)
  never-fails v = within-never (stream host v) (stream-within v)

  -- ... so neither does an error boundary ...
  @0 catch-never-fails : ∀ {p ε k} (f : View Id ready never k) (c : View Id p ε k) →
    Named [] (stream host (catch f c))
  catch-never-fails f c = never-fails (catch f c)

  -- ... nor a client component that neither waits nor fails.
  @0 client-never-fails : ∀ {k} (c : Component client ready never k) →
    Named [] (stream-setup host c)
  client-never-fails c = within-never (stream-setup host c) (setup-within c)
