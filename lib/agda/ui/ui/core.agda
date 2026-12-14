{-# OPTIONS --safe --without-K #-}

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
open import prelude.bool using (Bool)
open import prelude.list using (List)
open import prelude.logic using (⊤)
open import prelude.nat using (ℕ)
open import prelude.string using (String)
open import ui.availability using
  (Availability; ready; mayWait; _⊔_; Environment; server; client)
open import ui.html using
  (Tag; Kind; flow; phrasing; _⊑_; produces; inside; Void; Attr; Event)
open import ui.wire using (Serial)

------------------------------------------------------------------------
-- Programs: setup, actions and tasks

-- Component setup runs once in an environment; an action runs in an event
-- handler; a task is asynchronous work that the host runs.
data Phase : Set where
  setup : Environment → Phase
  action task : Phase

data Op (R : Set → Set) : Phase → Set → Set₁
data Prog (R : Set → Set) (φ : Phase) {b} (B : Set b) : Set (lsuc lzero ⊔ˡ b)
record Remote (A B : Set) : Set₁
data Signal (R : Set → Set) : Availability → Set → Set₁

-- A task does not touch cells, so it works for every representation.
Task : Set → Set₁
Task A = ∀ {R} → Prog R task A

-- The primitive operations of each phase.
data Op R where
  new-cell : ∀ {A} → A → Op R (setup client) (R A)
  read-backend : ∀ {A} → (Backend → A) → Op R (setup server) A
  await-task : ∀ {A} → Task A → Op R (setup server) A
  write : ∀ {A} → R A → A → Op R action ⊤
  update : ∀ {A} → R A → (A → A) → Op R action ⊤
  sample-now : ∀ {A} → Signal R ready A → Op R action A
  perform-task : ∀ {A} → Task A → Op R action A
  layer : ∀ {A B} → R A → (A → A) → Task B → (A → B → A) → Op R action B
  fail-task : ∀ {A} → String → Op R task A
  fetch-text : String → Op R task String
  call-remote-task : ∀ {A B} → Remote A B → A → Op R task B
  wait : ℕ → Op R task ⊤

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
  observe : ∀ {A} → R A → Signal R ready A
  constant : ∀ {A} → A → Signal R ready A
  map : ∀ {p A B} → (A → B) → Signal R p A → Signal R p B
  combine : ∀ {p q A B C} → (A → B → C) → Signal R p A → Signal R q B →
    Signal R (p ⊔ q) C
  async : ∀ {p A B} → Signal R p A → (A → Task B) → Signal R mayWait B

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
  await : ∀ {A} → Task A → Server R A
  await t = step (await-task t) return

  set : ∀ {A} → Cell R A → A → Action R ⊤
  set c v = step (write c v) return

  modify : ∀ {A} → Cell R A → (A → A) → Action R ⊤
  modify c f = step (update c f) return

  sample : ∀ {A} → Signal R ready A → Action R A
  sample s = step (sample-now s) return

  perform : ∀ {A} → Task A → Action R A
  perform t = step (perform-task t) return

  -- Show `update` at once, run the task, and replace the layer with
  -- `commit` of its result, or remove it if the task fails.
  optimistic : ∀ {A B} → Cell R A → (A → A) → Task B → (A → B → A) →
    Action R B
  optimistic c u t k = step (layer c u t k) return

  computed : ∀ {A B} → Cell R A → (A → B) → Signal R ready B
  computed c f = map f (observe c)

  infixl 4 _<$>_ _<*>_

  _<$>_ : ∀ {p A B} → (A → B) → Signal R p A → Signal R p B
  _<$>_ = map

  -- Idiom brackets: `⦇ _*_ price quantity ⦈` combines two signals.
  pure : ∀ {A} → A → Signal R ready A
  pure = constant

  _<*>_ : ∀ {p q A B} → Signal R p (A → B) → Signal R q A →
    Signal R (p ⊔ q) B
  f <*> x = combine (λ g a → g a) f x

done : ∀ {A} → A → Task A
done x = return x

failed : ∀ {A} → String → Task A
failed m = step (fail-task m) return

fetch : String → Task String
fetch url = step (fetch-text url) return

call : ∀ {A B} → Remote A B → A → Task B
call f x = step (call-remote-task f x) return

delay : ℕ → Task ⊤
delay n = step (wait n) return

expose : ∀ {A B} ⦃ _ : Serial A ⦄ ⦃ _ : Serial B ⦄ → String →
  (∀ {R} → A → Server R B) → Remote A B
expose ⦃ a ⦄ ⦃ b ⦄ n h = remote n a b h

-- Call a server function from an event handler.
call-remote : ∀ {R A B} → Remote A B → A → Action R B
call-remote f x = perform (call f x)

------------------------------------------------------------------------
-- Views

data Handler (R : Set → Set) (t : Tag) : Set₁ where
  on : ∀ {P} → Event t P → (P → Action R ⊤) → Handler R t

data Prop (R : Set → Set) : Availability → Tag → Set₁ where
  attr : ∀ {p t A} → Attr t A → Signal R p A → Prop R p t

data Props (R : Set → Set) : Availability → Tag → Set₁ where
  [] : ∀ {t} → Props R ready t
  _∷_ : ∀ {p q t} → Prop R p t → Props R q t → Props R (p ⊔ q) t

data View (R : Set → Set) : Availability → Kind → Set₁
data Children (R : Set → Set) : Availability → Kind → Set₁

data View R where
  text : ∀ {k} ⦃ _ : phrasing ⊑ k ⦄ → String → View R ready k
  show : ∀ {p k} ⦃ _ : phrasing ⊑ k ⦄ → Signal R p String → View R p k
  element : ∀ {p q k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ → Props R p t →
    List (Handler R t) → Children R q (inside t) → View R (p ⊔ q) k
  void : ∀ {p k} (t : Tag) ⦃ _ : produces t ⊑ k ⦄ ⦃ _ : Void t ⦄ →
    Props R p t → List (Handler R t) → View R p k
  switch : ∀ {p q r k} → Signal R p Bool → View R q k → View R r k →
    View R (p ⊔ q ⊔ r) k
  each : ∀ {p q k A} → Signal R p (List A) → (A → View R q k) →
    View R (p ⊔ q) k
  -- The boundary shows `fallback` while `content` waits.
  suspense : ∀ {k} → View R ready k → View R mayWait k → View R ready k
  -- A client component placed in a view, for example in a server page.
  island : ∀ {p k} → (∀ {R′} → Client R′ (View R′ p k)) → View R p k
  -- A child component, set up when its parent mounts.
  nested : ∀ {p k} → Client R (View R p k) → View R p k

data Children R where
  [] : ∀ {k} → Children R ready k
  _∷_ : ∀ {p q k} → View R p k → Children R q k → Children R (p ⊔ q) k

------------------------------------------------------------------------
-- Components

-- A component that runs in `e` and renders a view of availability `p`.
Component : Environment → Availability → Kind → Set₁
Component e p k = ∀ {R} → UI R (View R p k) e

-- `Client View` in the design notes: a client component that never waits.
ClientView : Set₁
ClientView = Component client ready flow
