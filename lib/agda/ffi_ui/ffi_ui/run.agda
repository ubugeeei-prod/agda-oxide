{-# OPTIONS --without-K --erasure #-}

-- A runtime for `ui.core` views, written in Agda over the DOM bindings of
-- `ffi_js`, so that a component compiled to Wasm runs its signal graph,
-- reconciliation and handlers in Wasm and leaves the browser only for DOM
-- calls (decision 1367). The JavaScript build runs the same module, which
-- makes the two builds a differential test of each other.
--
-- * A cell is a reference to its value and to the bindings that read it.
--   Writing a cell clears its readers and reruns them; each rerun reads
--   again and so subscribes again.
-- * A binding belongs to a region with a liveness flag. A removed list
--   item clears its region's flag, so its bindings stop rerunning.
-- * A keyed list `for` reconciles with `ui.keyed.reconcile`: a key shown
--   before keeps its node (`ui.keyed.keeps-nodes`), a new key mounts a new
--   node, a dropped key's node is removed, and the nodes are then put in
--   the new order.
-- * Asynchronous signals, tasks, `switch` and `each` are reported as
--   unsupported when they are reached; they come next.
module ffi_ui.run (Backend : Set) where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; suc; _+_; _==_)
open import Agda.Builtin.String using (String; primStringEquality)
open import Agda.Builtin.Unit using (⊤; tt)
open import ffi_js.effect using (JS; pure; _>>=_; _>>_)
open import ffi_js.ref using (Ref; new; get; put)
open import ffi_js.dom using
  ( Document; Element; Node; window; Window-document
  ; Document-createElement; Document-createTextNode; Document-getElementById
  ; Element-as-Node; Text-as-Node; Node-as-EventTarget; Node-appendChild
  ; Node-removeChild; EventTarget-addEventListener; Element-setAttribute
  ; Element-removeAttribute; set-Text-data; set-Node-textContent
  )
  renaming (Event to DomEvent)
open import prelude.decidable using (DecEq)
open import ui.html using
  ( Attr; Event; Key; tag-name; attr-name; encode; event-name; value
  ; click; focus; keydown; input-event
  ; arrow-left; arrow-right; home; end; enter; escape; other
  )
open import ui.availability using (client)
open import ui.keyed using (Entry; _↦_; reconcile)
open import ui.core Backend using
  ( Prog; return; step; setup; action; new-cell; write; update; sample-now
  ; Signal; observe; constant; map; combine; async
  ; View; text; show; element; void; switch; each; suspense; catch; island
  ; nested; for; Children; Props; Prop; attr; Handler; on; []; _∷_
  )

------------------------------------------------------------------------
-- Host operations that `ffi_js.dom` does not cover

postulate
  unsupported : {A : Set} → String → JS A
  event-value : DomEvent → JS String
  event-key : DomEvent → JS String
  set-value : Element → String → JS ⊤

{-# COMPILE JS unsupported = _ => m => () => { throw new Error("ui runtime: " + m + " is not supported yet"); } #-}
{-# COMPILE JS event-value = e => () => e.target.value #-}
{-# COMPILE JS event-key = e => () => e.key #-}
{-# COMPILE JS set-value = e => v => () => { if (e.value !== v) e.value = v; } #-}

{-# COMPILE WASM unsupported = action erased any -> any | (m) => { throw new Error("ui runtime: " + m + " is not supported yet"); } #-}
{-# COMPILE WASM event-value = action any -> any | (e) => e.target.value #-}
{-# COMPILE WASM event-key = action any -> any | (e) => e.key #-}
{-# COMPILE WASM set-value = action any any -> unit | (e, v) => { if (e.value !== v) e.value = v; } #-}

------------------------------------------------------------------------
-- Cells and bindings

record Cell (A : Set) : Set where
  constructor cell
  field
    current : Ref A
    readers : Ref (List (JS ⊤))

open Cell using (current; readers)

-- A region's bindings rerun while its flag is set.
Region : Set
Region = Ref Bool

run-all : List (JS ⊤) → JS ⊤
run-all [] = pure tt
run-all (a ∷ as) = a >> run-all as

notify : ∀ {A} → Cell A → JS ⊤
notify c = get (readers c) >>= λ rs → put (readers c) [] >> run-all rs

subscribe : ∀ {A} → Cell A → JS ⊤ → JS ⊤
subscribe c me = get (readers c) >>= λ rs → put (readers c) (me ∷ rs)

-- The current value of a signal; [me] reruns the reader when a cell it
-- read changes.
read : ∀ {p} {@0 ε} {A} → Signal Cell p ε A → JS ⊤ → JS A
read (observe c) me = subscribe c me >> get (current c)
read (constant x) _ = pure x
read (map f s) me = read s me >>= λ a → pure (f a)
read (combine f s t) me = read s me >>= λ a → read t me >>= λ b → pure (f a b)
read (async _ _) _ = unsupported "an asynchronous signal"

-- Show a signal now and again after each change, while the region lives.
bind : ∀ {p} {@0 ε} {A} → Region → Signal Cell p ε A → (A → JS ⊤) → JS ⊤
bind alive s shown = new (pure tt) >>= λ self → put self (run self) >> run self
  where
  when : Bool → JS ⊤ → JS ⊤
  when true a = a
  when false _ = pure tt
  run : Ref (JS ⊤) → JS ⊤
  run self = get alive >>= λ on → when on (get self >>= λ me → read s me >>= shown)

------------------------------------------------------------------------
-- Actions

act : ∀ {B} → Prog Cell action B → JS B
act (return b) = pure b
act (step (write c v) k) = put (current c) v >> notify c >> act (k tt)
act (step (update c f) k) =
  get (current c) >>= λ v → put (current c) (f v) >> notify c >> act (k tt)
act (step (sample-now s) k) = read s (pure tt) >>= λ v → act (k v)
act (step _ _) = unsupported "a task in an action"

key-of : String → Key
key-of k =
  pick "ArrowLeft" arrow-left (pick "ArrowRight" arrow-right (pick "Home" home
    (pick "End" end (pick "Enter" enter (pick "Escape" escape other)))))
  where
  choose : Bool → Key → Key → Key
  choose true x _ = x
  choose false _ y = y
  pick : String → Key → Key → Key
  pick name x y = choose (primStringEquality k name) x y

-- What a handler of an event receives.
payload : ∀ {t P} → Event t P → DomEvent → JS P
payload click _ = pure tt
payload focus _ = pure tt
payload input-event e = event-value e
payload keydown e = event-key e >>= λ k → pure (key-of k)

------------------------------------------------------------------------
-- Mounting

-- One shown item of a keyed list.
record Row (K : Set) : Set where
  constructor row
  field
    key : K
    slot : Nat
    node : Node
    live : Region

entries : ∀ {K} → List (Row K) → List (Entry K)
entries [] = []
entries (row k n _ _ ∷ rs) = (k ↦ n) ∷ entries rs

find-row : ∀ {K} → Nat → List (Row K) → Maybe (Row K)
find-row n [] = nothing
find-row n (r ∷ rs) with Row.slot r == n
... | true = just r
... | false = find-row n rs

kept : ∀ {K} → Row K → List (Entry K) → Bool
kept r [] = false
kept r ((_ ↦ n) ∷ es) with Row.slot r == n
... | true = true
... | false = kept r es

keys : ∀ {A K : Set} → (A → K) → List A → List K
keys f [] = []
keys f (x ∷ xs) = f x ∷ keys f xs

module _ (d : Document) where

  render : ∀ {t A} → Element → Attr t A → A → JS ⊤
  render e value v = set-value e v
  render e a v = shown (encode a v)
    where
    shown : Maybe String → JS ⊤
    shown (just written) = Element-setAttribute e (attr-name a) written
    shown nothing = Element-removeAttribute e (attr-name a)

  properties : ∀ {p} {@0 ε} {t} → Region → Element → Props Cell p ε t → JS ⊤
  properties alive e [] = pure tt
  properties alive e (attr a s ∷ ps) =
    bind alive s (render e a) >> properties alive e ps

  handlers : ∀ {t} → Element → List (Handler Cell t) → JS ⊤
  handlers e [] = pure tt
  handlers e (on ev h ∷ hs) =
    EventTarget-addEventListener (Node-as-EventTarget (Element-as-Node e))
      (event-name ev) (λ x → payload ev x >>= λ p → act (h p))
    >> handlers e hs

  box : JS Element
  box = Document-createElement d "span" >>= λ b →
    Element-setAttribute b "style" "display: contents" >> pure b

  mount : ∀ {p} {@0 ε k} → Region → View Cell p ε k → JS Node
  mount-setup : ∀ {p} {@0 ε k} → Region → Prog Cell (setup client) (View Cell p ε k) → JS Node
  children : ∀ {p} {@0 ε k} → Region → Node → Children Cell p ε k → JS ⊤
  update-rows : ∀ {p} {@0 ε k} {A K} → Region → DecEq K → (A → K) →
    (A → View Cell p ε k) → Element → Ref (List (Row K)) → Ref Nat →
    List A → JS ⊤
  place : ∀ {p} {@0 ε k} {A K} → Region → (A → View Cell p ε k) → List (Row K) →
    List (Entry K) → List A → JS (List (Row K))

  mount alive (text s) = Document-createTextNode d s >>= λ t → pure (Text-as-Node t)
  mount alive (show s) =
    Document-createTextNode d "" >>= λ t →
    bind alive s (set-Text-data t) >> pure (Text-as-Node t)
  mount alive (element t ps hs cs) =
    Document-createElement d (tag-name t) >>= λ e →
    properties alive e ps >> handlers e hs >>
    children alive (Element-as-Node e) cs >> pure (Element-as-Node e)
  mount alive (void t ps hs) =
    Document-createElement d (tag-name t) >>= λ e →
    properties alive e ps >> handlers e hs >> pure (Element-as-Node e)
  mount alive (suspense _ content) = mount alive content
  mount alive (catch _ content) = mount alive content
  mount alive (nested c) = mount-setup alive c
  mount alive (island c) = mount-setup alive c
  mount alive (for eq key s item) =
    box >>= λ b → new [] >>= λ rows → new 0 >>= λ fresh →
    bind alive s (update-rows alive eq key item b rows fresh) >>
    pure (Element-as-Node b)
  mount alive (switch _ _ _) = unsupported "switch"
  mount alive (each _ _) = unsupported "each"

  mount-setup alive (return v) = mount alive v
  mount-setup alive (step (new-cell x) k) =
    new x >>= λ r → new [] >>= λ rs → mount-setup alive (k (cell r rs))

  children alive parent [] = pure tt
  children alive parent (v ∷ vs) =
    mount alive v >>= λ n → Node-appendChild parent n >> children alive parent vs

  -- Remove the rows of dropped keys, then append every row in the new
  -- order; appending a node already in the box moves it.
  update-rows alive eq key item b rows fresh xs =
    get rows >>= λ old → get fresh >>= λ n →
    let new-entries = reconcile eq (entries old) (keys key xs) n in
    place alive item old new-entries xs >>= λ placed →
    drop old new-entries >> append placed >>
    put rows placed >> put fresh (n + count new-entries)
    where
    count : ∀ {K} → List (Entry K) → Nat
    count [] = 0
    count (_ ∷ es) = suc (count es)
    drop : ∀ {K} → List (Row K) → List (Entry K) → JS ⊤
    drop [] _ = pure tt
    drop (r ∷ rs) es with kept r es
    ... | true = drop rs es
    ... | false =
      put (Row.live r) false >> Node-removeChild (Element-as-Node b) (Row.node r)
      >> drop rs es
    append : ∀ {K} → List (Row K) → JS ⊤
    append [] = pure tt
    append (r ∷ rs) = Node-appendChild (Element-as-Node b) (Row.node r) >> append rs

  place alive item old [] _ = pure []
  place alive item old (_ ∷ _) [] = pure []
  place alive item old ((k ↦ n) ∷ es) (x ∷ xs) with find-row n old
  ... | just r = place alive item old es xs >>= λ rs → pure (r ∷ rs)
  ... | nothing =
    new true >>= λ live → mount live (item x) >>= λ node →
    place alive item old es xs >>= λ rs → pure (row k n node live ∷ rs)

-- Mount a component into the element with the given id, replacing its
-- children.
start : ∀ {p} {@0 ε k} → String → Prog Cell (setup client) (View Cell p ε k) → JS ⊤
start id component =
  window >>= λ w → Window-document w >>= λ d →
  Document-getElementById d id >>= into d
  where
  into : Document → Maybe Element → JS ⊤
  into d nothing = pure tt
  into d (just root) =
    new true >>= λ alive → mount-setup d alive component >>= λ n →
    set-Node-textContent (Element-as-Node root) (just "") >>
    Node-appendChild (Element-as-Node root) n >> pure tt
