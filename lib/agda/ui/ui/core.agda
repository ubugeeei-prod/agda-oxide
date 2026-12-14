{-# OPTIONS --safe --without-K --erasure #-}

-- The typed core of the UI framework: cells, signals, actions, tasks,
-- server functions, components and views.
--
-- * A `Cell` is a writable source. A `Signal p A` is a time-varying value
--   that is `ready` or `mayWait`; there is no pure `read`, and the current
--   value of a signal is only available to an `Action` through `sample`.
-- * `async` turns a signal and a task into a signal that may wait, and
--   everything computed from it may wait too. A `View p` that may wait only
--   becomes a `View ready` inside `suspense`, so rendering an asynchronous
--   signal without a boundary is a type error.
-- * `UI e A` is component setup in the environment `e`. Cells exist only
--   on the client and backend queries only on the server, so using one in
--   the other environment is a type error.
-- * A task names the errors it may fail with in its error row, and each
--   operation that can fail needs its error's name there. An asynchronous
--   signal fails with its task's errors. `catch` turns a view that may
--   fail into one that never fails, so a missing error boundary, or an
--   error that a task's row does not name, is a type error too.
-- * A `Remote A B` is a server function exposed to clients. Its argument
--   and result need `Serial` instances.
--
-- Cell references are abstract: every type takes the representation `R`
-- of references, and a component is polymorphic in it. An interpreter
-- chooses `R`, so a component cannot inspect a reference or forge one.
-- The module takes the type of the server's backend, which only server
-- code may query.
module ui.core (Backend : Set) where

open import Agda.Primitive using (lsuc; lzero) renaming (_⊔_ to _⊔ˡ_)
open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (DecEq)
open import prelude.either using (Either; left; right)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤)
open import prelude.nat using (ℕ)
open import prelude.string using (String)
open import ui.availability using
  ( Availability; ready; mayWait; _⊔_; Faults; never; _∪_; ErrorName; rejected
  ; network; remote; only; _∈ᶠ_; _∖_
  ; Environment; server; client
  )
open import ui.html using
  ( Tag; Kind; flow; phrasing; _⊑_; produces; inside; Void; Attr; Event; Key
  ; click; focus; keydown; input-event
  )
open import ui.wire using (Serial)

------------------------------------------------------------------------
-- Programs: setup, actions and tasks

-- Component setup runs once in an environment; an action runs in an event
-- handler; a task is asynchronous work that the host runs, and its erased
-- error row names the errors it may fail with.
data Phase : Set where
  setup : Environment → Phase
  action : Phase
  task : @0 Faults → Phase

data Op (R : Set → Set) : Phase → Set → Set₁
data Prog (R : Set → Set) (φ : Phase) {b} (B : Set b) : Set (lsuc lzero ⊔ˡ b)
record Remote (A B : Set) : Set₁
data Signal (R : Set → Set) : Availability → @0 Faults → Set → Set₁

-- A task does not touch cells, so it works for every representation.
Task : @0 Faults → Set → Set₁
Task φ A = ∀ {R} → Prog R (task φ) A

-- The primitive operations of each phase.
data Op R where
  new-cell : ∀ {A} → A → Op R (setup client) (R A)
  read-backend : ∀ {A} → (Backend → A) → Op R (setup server) A
  await-task : ∀ {@0 φ} {A} → Task φ A → Op R (setup server) A
  write : ∀ {A} → R A → A → Op R action ⊤
  update : ∀ {A} → R A → (A → A) → Op R action ⊤
  sample-now : ∀ {@0 ε} {A} → Signal R ready ε A → Op R action A
  perform-task : ∀ {@0 φ} {A} → Task φ A → Op R action A
  layer : ∀ {@0 φ} {A B} → R A → (A → A) → Task φ B → (A → B → A) → Op R action B
  -- An operation that can fail needs its error's name in the task's row.
  fail-task : ∀ {@0 φ} {A} ⦃ @0 _ : rejected ∈ᶠ φ ⦄ → String → Op R (task φ) A
  fetch-text : ∀ {@0 φ} ⦃ @0 _ : network ∈ᶠ φ ⦄ → String → Op R (task φ) String
  call-remote-task : ∀ {@0 φ} {A B} ⦃ @0 _ : remote ∈ᶠ φ ⦄ → Remote A B → A →
    Op R (task φ) B
  wait : ∀ {@0 φ} → ℕ → Op R (task φ) ⊤
  -- Run a task and turn a failure named `e` into `left message`. What
  -- remains of its row is `φ ∖ e`, inside the row of the enclosing task.
  attempt-task : ∀ {@0 φ ψ} {A} (e : ErrorName) → @0 (∀ {n} → n ∈ᶠ φ ∖ e → n ∈ᶠ ψ) →
    Task φ A → Op R (task ψ) (Either String A)

data Prog R φ B where
  return : B → Prog R φ B
  step : ∀ {A} → Op R φ A → (A → Prog R φ B) → Prog R φ B

-- A server function that clients may call. Only `expose` builds one.
record Remote A B where
  inductive
  constructor remote
  field
    name : String
    input : Serial A
    output : Serial B
    handler : ∀ {R} → A → Prog R (setup server) B

data Signal R where
  observe : ∀ {A} → R A → Signal R ready never A
  constant : ∀ {A} → A → Signal R ready never A
  map : ∀ {p} {@0 ε} {A B} → (A → B) → Signal R p ε A → Signal R p ε B
  combine : ∀ {p q} {@0 ε φ} {A B C} → (A → B → C) → Signal R p ε A →
    Signal R q φ B → Signal R (p ⊔ q) (ε ∪ φ) C
  -- An asynchronous signal fails with its task's errors and its source's.
  async : ∀ {p} {@0 ε φ} {A B} → Signal R p ε A → (A → Task φ B) →
    Signal R mayWait (φ ∪ ε) B

module _ {R : Set → Set} {φ : Phase} where

  infixl 1 _>>=_ _>>_

  -- Sequencing for every phase, so one `do` notation serves setup,
  -- handlers and tasks.
  _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → Prog R φ A → (A → Prog R φ B) →
    Prog R φ B
  return x >>= k = k x
  step o c >>= k = step o (λ y → c y >>= k)

  _>>_ : ∀ {a b} {A : Set a} {B : Set b} → Prog R φ A → Prog R φ B →
    Prog R φ B
  m >> n = m >>= λ _ → n

-- Component setup in an environment, ending in a value such as a view.
UI : (Set → Set) → ∀ {b} → Set b → Environment → Set (lsuc lzero ⊔ˡ b)
UI R B e = Prog R (setup e) B

Server Client : ∀ {b} → (Set → Set) → Set b → Set (lsuc lzero ⊔ˡ b)
Server R B = UI R B server
Client R B = UI R B client

-- What an event handler does. Reading the current value of a signal is an
-- action, never a pure function.
Action : (Set → Set) → Set → Set₁
Action R A = Prog R action A

Cell : (Set → Set) → Set → Set
Cell R A = R A

module _ {R : Set → Set} where

  -- A new cell, created once when the component mounts.
  signal : ∀ {A} → A → Client R (Cell R A)
  signal v = step (new-cell v) return

  -- A read of the server's backend.
  query : ∀ {A} → (Backend → A) → Server R A
  query f = step (read-backend f) return

  -- The server may wait for a task before it streams the result.
  await : ∀ {@0 φ} {A} → Task φ A → Server R A
  await t = step (await-task t) return

  set : ∀ {A} → Cell R A → A → Action R ⊤
  set c v = step (write c v) return

  modify : ∀ {A} → Cell R A → (A → A) → Action R ⊤
  modify c f = step (update c f) return

  sample : ∀ {ε A} → Signal R ready ε A → Action R A
  sample s = step (sample-now s) return

  perform : ∀ {@0 φ} {A} → Task φ A → Action R A
  perform t = step (perform-task t) return

  -- Show `update` at once, run the task, and replace the layer with
  -- `commit` of its result, or remove it if the task fails.
  optimistic : ∀ {@0 φ} {A B} → Cell R A → (A → A) → Task φ B → (A → B → A) →
    Action R B
  optimistic c u t k = step (layer c u t k) return

  computed : ∀ {A B} → Cell R A → (A → B) → Signal R ready never B
  computed c f = map f (observe c)

  infixl 4 _<$>_ _<*>_

  _<$>_ : ∀ {p ε A B} → (A → B) → Signal R p ε A → Signal R p ε B
  _<$>_ = map

  -- Idiom brackets: `⦇ _*_ price quantity ⦈` combines two signals.
  pure : ∀ {A} → A → Signal R ready never A
  pure = constant

  _<*>_ : ∀ {p q ε φ A B} → Signal R p ε (A → B) → Signal R q φ A →
    Signal R (p ⊔ q) (ε ∪ φ) B
  f <*> x = combine (λ g a → g a) f x

done : ∀ {@0 φ} {A} → A → Task φ A
done x = return x

failed : ∀ {@0 φ} {A} ⦃ @0 _ : rejected ∈ᶠ φ ⦄ → String → Task φ A
failed m = step (fail-task m) return

fetch : ∀ {@0 φ} ⦃ @0 _ : network ∈ᶠ φ ⦄ → String → Task φ String
fetch url = step (fetch-text url) return

call : ∀ {@0 φ} {A B} ⦃ @0 _ : remote ∈ᶠ φ ⦄ → Remote A B → A → Task φ B
call f x = step (call-remote-task f x) return

delay : ∀ {@0 φ} → ℕ → Task φ ⊤
delay n = step (wait n) return

-- Handle the error `e` of a task: a failure named `e` becomes
-- `left message`, a result `right x`, and every other failure still fails.
-- The row loses `e` and nothing else (`ui.availability.∖-removes`,
-- `∖-keeps`, `∖-within`).
try : ∀ {@0 φ} {A} (e : ErrorName) → Task φ A → Task (φ ∖ e) (Either String A)
try e t = step (attempt-task e (λ n → n) t) return

-- A signal that follows `s` after `n` milliseconds of quiet. It is
-- asynchronous like `async`, which keeps only the latest run, so a value
-- that is replaced within `n` never arrives. Waiting cannot fail, so it
-- fails only as `s` does.
debounce : ∀ {R p ε A} → ℕ → Signal R p ε A → Signal R mayWait ε A
debounce n s = async {φ = never} s (λ a → delay n >> done a)

expose : ∀ {A B} ⦃ _ : Serial A ⦄ ⦃ _ : Serial B ⦄ → String →
  (∀ {R} → A → Server R B) → Remote A B
expose ⦃ a ⦄ ⦃ b ⦄ n h = remote n a b h

-- Call a server function from an event handler.
call-remote : ∀ {R A B} → Remote A B → A → Action R B
call-remote f x = perform {φ = only remote} (call f x)

------------------------------------------------------------------------
-- Views

data Handler (R : Set → Set) (t : Tag) : Set₁ where
  on : ∀ {P} → Event t P → (P → Action R ⊤) → Handler R t

-- What a handler of an event is given. An event without a payload takes an
-- action, and an event with one takes a function of it. So
-- `react click (modify n suc)` and `react input-event (set query)` are both
-- handlers, and the markup `onClick={…}` and `onInput={…}` elaborate to them.
Reaction : ∀ {t P} → (Set → Set) → Event t P → Set₁
Reaction R click = Action R ⊤
Reaction R focus = Action R ⊤
Reaction R keydown = Key → Action R ⊤
Reaction R input-event = String → Action R ⊤

react : ∀ {R t P} (e : Event t P) → Reaction R e → Handler R t
react click a = on click (λ _ → a)
react focus a = on focus (λ _ → a)
react keydown f = on keydown f
react input-event f = on input-event f

-- Faults and kinds are erased: they exist only to type views and are absent
-- from the values that compiled code builds. So are the instance proofs
-- about tags and kinds. Availability stays: the first render in `ui.ssr`
-- decides by it whether a value may still be waiting.
data Prop (R : Set → Set) : Availability → @0 Faults → Tag → Set₁ where
  attr : ∀ {p} {@0 ε} {t A} → Attr t A → Signal R p ε A → Prop R p ε t

data Props (R : Set → Set) : Availability → @0 Faults → Tag → Set₁ where
  [] : ∀ {t} → Props R ready never t
  _∷_ : ∀ {p q} {@0 ε φ} {t} → Prop R p ε t → Props R q φ t →
    Props R (p ⊔ q) (ε ∪ φ) t

data View (R : Set → Set) : Availability → @0 Faults → @0 Kind → Set₁
data Children (R : Set → Set) : Availability → @0 Faults → @0 Kind → Set₁

data View R where
  text : ∀ {@0 k} ⦃ @0 _ : phrasing ⊑ k ⦄ → String → View R ready never k
  show : ∀ {p} {@0 ε k} ⦃ @0 _ : phrasing ⊑ k ⦄ → Signal R p ε String →
    View R p ε k
  element : ∀ {p q} {@0 ε φ k} (t : Tag) ⦃ @0 _ : produces t ⊑ k ⦄ →
    Props R p ε t → List (Handler R t) → Children R q φ (inside t) →
    View R (p ⊔ q) (ε ∪ φ) k
  void : ∀ {p} {@0 ε k} (t : Tag) ⦃ @0 _ : produces t ⊑ k ⦄ ⦃ @0 _ : Void t ⦄ →
    Props R p ε t → List (Handler R t) → View R p ε k
  switch : ∀ {p q r} {@0 ε φ ψ k} → Signal R p ε Bool → View R q φ k →
    View R r ψ k → View R (p ⊔ q ⊔ r) (ε ∪ φ ∪ ψ) k
  each : ∀ {p q} {@0 ε φ k} {A} → Signal R p ε (List A) → (A → View R q φ k) →
    View R (p ⊔ q) (ε ∪ φ) k
  -- The boundary shows `fallback` while `content` waits.
  suspense : ∀ {@0 ε φ k} → View R ready ε k → View R mayWait φ k →
    View R ready (ε ∪ φ) k
  -- The error boundary shows `fallback` if `content` fails.
  catch : ∀ {p} {@0 ε k} → View R ready never k → View R p ε k →
    View R p never k
  -- A client component placed in a view, for example in a server page.
  island : ∀ {p} {@0 ε k} → (∀ {R′} → Client R′ (View R′ p ε k)) →
    View R p ε k
  -- A child component, set up when its parent mounts.
  nested : ∀ {p} {@0 ε k} → Client R (View R p ε k) → View R p ε k
  -- A list keyed by a decidable key. When the list changes, an item whose
  -- key was shown before keeps its node (`ui.keyed.keeps-nodes`).
  for : ∀ {p q} {@0 ε φ k} {A K : Set} → DecEq K → (A → K) → Signal R p ε (List A) →
    (A → View R q φ k) → View R (p ⊔ q) (ε ∪ φ) k

data Children R where
  [] : ∀ {@0 k} → Children R ready never k
  _∷_ : ∀ {p q} {@0 ε φ k} → View R p ε k → Children R q φ k →
    Children R (p ⊔ q) (ε ∪ φ) k

------------------------------------------------------------------------
-- Handled errors

lefts : ∀ {A : Set} → Either String A → List String
lefts (left m) = m ∷ []
lefts (right _) = []

rights : ∀ {A : Set} → Either String A → List A
rights (left _) = []
rights (right x) = x ∷ []

is-left : ∀ {A : Set} → Either String A → Bool
is-left (left _) = true
is-left (right _) = false

-- Show an error that a task handled with `try`, or its result. It is
-- built from `switch` and `each`, so it adds no constructor.
handled : ∀ {R p q r} {@0 ε φ ψ k} {A} → Signal R p ε (Either String A) →
  (String → View R q φ k) → (A → View R r ψ k) →
  View R (p ⊔ (p ⊔ q) ⊔ (p ⊔ r)) (ε ∪ (ε ∪ φ) ∪ (ε ∪ ψ)) k
handled s on-error on-value =
  switch (map is-left s) (each (map lefts s) on-error) (each (map rights s) on-value)

------------------------------------------------------------------------
-- Components

-- A component that runs in `e` and renders a view of availability `p`
-- that fails as `ε` says.
Component : Environment → Availability → Faults → Kind → Set₁
Component e p ε k = ∀ {R} → UI R (View R p ε k) e

-- `Client View` in the design notes: a client component that neither
-- waits nor fails.
ClientView : Set₁
ClientView = Component client ready never flow
