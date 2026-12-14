{-# OPTIONS --safe --without-K --erasure #-}

-- The components of the design notes, written against `ui.core`. Each
-- definition is checked by both checkers; the README lists the variants
-- that must fail and the errors they give.
module ui.core_examples where

open import prelude.list using (List; []; _∷_)
open import prelude.logic using (⊤; tt)
open import prelude.nat using (ℕ; zero; suc; _*_; _≟ℕ_)
open import prelude.string using (String; _++ˢ_; _≟ˢ_; from-list; show-ℕ)
open import ui.availability using
  (ready; mayWait; never; only; rejected; network; remote; _∪_; server; client)
open import ui.html using
  ( flow; div; p; h1; button; section; main; a; input; ul; li; class; href
  ; placeholder
  ; click; input-event
  )
  renaming (value to input-value)

-- What the server's backend holds for these examples.
record Backend : Set where
  field
    title : ℕ → String
    likes : ℕ → ℕ

open import ui.wire using (serial-ℕ)
open import ui.core Backend using
  ( Task; done; fetch; _>>=_; _>>_; return; signal; query; Remote; expose; UI
  ; Signal; observe; constant; computed; _<$>_; async; set; modify; call-remote
  ; optimistic; call; on; react; debounce; attr; View; text; show; element
  ; void; suspense; catch; island; for; []; _∷_; Component; ClientView; Cell
  ; Action; try; handled
  )

open import prelude.equality using (_≡_; refl)
open import prelude.maybe using (nothing; just)
open import prelude.logic using (_,_; fst)
open import ui.dom using (Node)
open import ui.ssr Backend using
  ( first-render; serve; value; waiting; failed; fault; Status; Host
  ; stream-setup; fetching
  )
open import ui.compile Backend using
  ( Cells; []; _∷_; Ref; ref; compile; start; output; play; list-eq; sweep-after; run
  ; Template; State; act; reruns; tables; module Table; entries; relisted; item-reran
  )
open import ui.keyed using (Entry; _↦_)
open import signals.graph using (here; there)
open import signals.dynamic using (log)

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

------------------------------------------------------------------------
-- 1. A counter

-- The view of the counter, given its cell.
counter-view : ∀ {R} → Cell R ℕ → View R ready never flow
counter-view count =
  element div (attr class (constant "counter") ∷ []) []
    ( element p [] [] (text "Count: " ∷ show (decimal <$> observe count) ∷ [])
    ∷ element p [] [] (text "Doubled: " ∷ show (decimal <$> doubled) ∷ [])
    ∷ element button [] (on click (λ _ → modify count suc) ∷ [])
        (text "Increment" ∷ [])
    ∷ element button [] (on click (λ _ → set count 0) ∷ [])
        (text "Reset" ∷ [])
    ∷ [])
  where
  doubled = computed count (λ n → n * 2)

counter : ClientView
counter = do
  count ← signal 0
  return (counter-view count)

------------------------------------------------------------------------
-- 3 and 4. An asynchronous profile inside a Suspense boundary

record User : Set where
  field
    name : String
    avatar : String

-- A fetch may fail with a network error, so the task's row names it.
fetch-user : ℕ → Task (only network) User
fetch-user n = do
  body ← fetch ("/users/" ++ˢ decimal n)
  done (record { name = body ; avatar = "/avatars/" ++ˢ decimal n })

-- Without `suspense`, the article has type
-- `View R mayWait (only network) flow`; without `catch`, the boundary has
-- type `View R ready (only network) flow`.
-- Either way the component would not check as a `ClientView`.
user-profile : ClientView
user-profile = do
  user-id ← signal 1
  let user = async (observe user-id) fetch-user
  return
    (element div [] []
      ( element button [] (on click (λ _ → modify user-id suc) ∷ [])
          (text "Next User" ∷ [])
      ∷ catch (element p [] [] (text "Could not load the user." ∷ []))
          (suspense (element p [] [] (text "Loading…" ∷ []))
            (element section [] []
              ( element a (attr href (User.avatar <$> user) ∷ []) []
                  (text "Avatar" ∷ [])
              ∷ element h1 [] [] (show (User.name <$> user) ∷ [])
              ∷ [])))
      ∷ []))

-- A component may leave the boundary to its caller, and its type names the
-- errors it may fail with.
profile-body : Component client mayWait (only network) flow
profile-body = do
  user-id ← signal 1
  return (element h1 [] [] (show (User.name <$> async (observe user-id) fetch-user) ∷ []))

------------------------------------------------------------------------
-- A search box whose handler reads the input's value

-- `react` takes an action for an event without a payload and a function
-- of the payload otherwise: `set query` receives the text of the input.
-- The results follow the query after 200 ms of quiet.
search-for : String → Task (only network) String
search-for q = fetch ("/search?q=" ++ˢ q)

search : ClientView
search = do
  query ← signal ""
  let results = async (debounce 200 (observe query)) search-for
  return
    (element div [] []
      ( void input
          (attr input-value (observe query) ∷ attr placeholder (constant "Search") ∷ [])
          (react input-event (set query) ∷ [])
      ∷ catch (element p [] [] (text "Search failed." ∷ []))
          (suspense (element p [] [] (text "Searching…" ∷ []))
            (element p [] [] (text "Results: " ∷ show results ∷ [])))
      ∷ []))

------------------------------------------------------------------------
-- A keyed list

-- Each todo is keyed by its text, so a todo keeps its node when others
-- are added, removed or moved (`ui.keyed.keeps-nodes`).
todo-list : ∀ {R} → Cell R (List String) → View R ready never flow
todo-list items =
  element ul [] []
    ( for _≟ˢ_ (λ item → item) (observe items)
        (λ item → element li [] [] (show (constant item) ∷ []))
    ∷ [])

todos : ClientView
todos = do
  items ← signal ("milk" ∷ "eggs" ∷ [])
  return (todo-list items)

------------------------------------------------------------------------
-- 5 and 6. A server page with a client island and a server function

-- Runs on the server only: it reads the backend.
like-article : ∀ {R} → ℕ → UI R ℕ server
like-article id = do
  n ← query (λ db → Backend.likes db id)
  return (suc n)

like : Remote ℕ ℕ
like = expose "like" like-article

like-button : ℕ → ℕ → ClientView
like-button id initial = do
  likes ← signal initial
  let submit = do
        n ← call-remote like id
        set likes n
  return
    (element button [] (on click (λ _ → submit) ∷ [])
      (text "♥ " ∷ show (decimal <$> observe likes) ∷ []))

-- The same button, showing the new count before the server answers.
optimistic-like-button : ℕ → ℕ → ClientView
optimistic-like-button id initial = do
  likes ← signal initial
  let submit = optimistic {φ = only remote} likes suc (call like id) (λ _ n → n) >> return tt
  return
    (element button [] (on click (λ _ → submit) ∷ [])
      (text "♥ " ∷ show (decimal <$> observe likes) ∷ []))

article-page : ℕ → Component server ready never flow
article-page id = do
  title ← query (λ db → Backend.title db id)
  likes ← query (λ db → Backend.likes db id)
  return
    (element main [] []
      ( element h1 [] [] (text title ∷ [])
      ∷ island (like-button id likes)
      ∷ []))

------------------------------------------------------------------------
-- The first render and the server's page

counter-html : first-render counter ≡
  ui.dom.element "div" (("class" , just "counter") ∷ [])
    ( ui.dom.element "p" [] (ui.dom.text "Count: " ∷ ui.dom.text "0" ∷ [])
    ∷ ui.dom.element "p" [] (ui.dom.text "Doubled: " ∷ ui.dom.text "0" ∷ [])
    ∷ ui.dom.element "button" [] (ui.dom.text "Increment" ∷ [])
    ∷ ui.dom.element "button" [] (ui.dom.text "Reset" ∷ [])
    ∷ [])
  ∷ []
counter-html = refl

-- On the first load the profile is still waiting, so the boundary shows
-- its fallback.
profile-html : first-render user-profile ≡
  ui.dom.element "div" []
    ( ui.dom.element "button" [] (ui.dom.text "Next User" ∷ [])
    ∷ ui.dom.element "p" [] (ui.dom.text "Loading…" ∷ [])
    ∷ [])
  ∷ []
profile-html = refl

------------------------------------------------------------------------
-- The profile streamed by the server

-- Once the host has fetched the user, the boundary shows the profile.
fetched : Host
fetched = fetching (λ _ → value "Ada")

profile-streamed : stream-setup fetched user-profile ≡ value
  ( ui.dom.element "div" []
      ( ui.dom.element "button" [] (ui.dom.text "Next User" ∷ [])
      ∷ ui.dom.element "section" []
          ( ui.dom.element "a" (("href" , just "/avatars/1") ∷ []) (ui.dom.text "Avatar" ∷ [])
          ∷ ui.dom.element "h1" [] (ui.dom.text "Ada" ∷ [])
          ∷ [])
      ∷ [])
  ∷ [])
profile-streamed = refl

-- A fetch that fails with a network error reaches the error boundary,
-- which shows its fallback.
offline : Host
offline = fetching (λ _ → failed (fault network "offline"))

profile-offline : stream-setup offline user-profile ≡ value
  ( ui.dom.element "div" []
      ( ui.dom.element "button" [] (ui.dom.text "Next User" ∷ [])
      ∷ ui.dom.element "p" [] (ui.dom.text "Could not load the user." ∷ [])
      ∷ [])
  ∷ [])
profile-offline = refl

------------------------------------------------------------------------
-- A profile that handles its own network error

-- `try network` turns a network failure into `left message` and leaves
-- the row `never`, so the profile needs a Suspense boundary but no error
-- boundary. `handled` shows the message or the user.
tried-profile : ClientView
tried-profile = do
  user-id ← signal 1
  let user = async (observe user-id) (λ n → try network (fetch-user n))
  return
    (element div [] []
      ( suspense (element p [] [] (text "Loading…" ∷ []))
          (handled user
            (λ m → element p [] [] (text "Offline: " ∷ show (constant m) ∷ []))
            (λ u → element h1 [] [] (text (User.name u) ∷ [])))
      ∷ []))

tried-first : first-render tried-profile ≡
  ui.dom.element "div" [] (ui.dom.element "p" [] (ui.dom.text "Loading…" ∷ []) ∷ []) ∷ []
tried-first = refl

tried-fetched : stream-setup fetched tried-profile ≡ value
  (ui.dom.element "div" [] (ui.dom.element "h1" [] (ui.dom.text "Ada" ∷ []) ∷ []) ∷ [])
tried-fetched = refl

tried-offline : stream-setup offline tried-profile ≡ value
  ( ui.dom.element "div" []
      (ui.dom.element "p" [] (ui.dom.text "Offline: " ∷ ui.dom.text "offline" ∷ []) ∷ [])
  ∷ [])
tried-offline = refl

backend : Backend
backend = record { title = λ _ → "Typed UIs" ; likes = λ _ → 3 }

no-tasks : Host
no-tasks _ = waiting

article-html : serve backend no-tasks (article-page 7) ≡ value
  ( ui.dom.element "main" []
      ( ui.dom.element "h1" [] (ui.dom.text "Typed UIs" ∷ [])
      ∷ ui.dom.element "button" [] (ui.dom.text "♥ " ∷ ui.dom.text "3" ∷ [])
      ∷ [])
  ∷ [])
article-html = refl

------------------------------------------------------------------------
-- Compiled views


-- The counter compiled against a store with one cell. Its first output is
-- the component's first render, and two increments update both texts.
counter-cells : Cells (ℕ ∷ [])
counter-cells = _≟ℕ_ ∷ []

increment : Action (Ref (ℕ ∷ [])) ⊤
increment = modify (ref here) suc

compiled-counter-starts :
  output counter-cells (compile (counter-view (ref here)))
    (start counter-cells (compile (counter-view (ref here))) (0 , tt)) ≡
  first-render counter
compiled-counter-starts = refl

compiled-counter-increments :
  output counter-cells (compile (counter-view (ref here)))
    (play counter-cells (compile (counter-view (ref here))) no-tasks
      (increment ∷ increment ∷ [])
      (start counter-cells (compile (counter-view (ref here))) (0 , tt))) ≡
  ui.dom.element "div" (("class" , just "counter") ∷ [])
    ( ui.dom.element "p" [] (ui.dom.text "Count: " ∷ ui.dom.text "2" ∷ [])
    ∷ ui.dom.element "p" [] (ui.dom.text "Doubled: " ∷ ui.dom.text "4" ∷ [])
    ∷ ui.dom.element "button" [] (ui.dom.text "Increment" ∷ [])
    ∷ ui.dom.element "button" [] (ui.dom.text "Reset" ∷ [])
    ∷ [])
  ∷ []
compiled-counter-increments = refl

-- The keyed list compiled: a write to the list's cell renders its region
-- again.
todo-cells : Cells (List String ∷ [])
todo-cells = list-eq _≟ˢ_ ∷ []

compiled-todos-write :
  output todo-cells (compile (todo-list (ref here)))
    (play todo-cells (compile (todo-list (ref here))) no-tasks
      (set (ref here) ("eggs" ∷ "bread" ∷ []) ∷ [])
      (start todo-cells (compile (todo-list (ref here))) (("milk" ∷ "eggs" ∷ []) , tt))) ≡
  ui.dom.element "ul" []
    ( ui.dom.element "li" [] (ui.dom.text "eggs" ∷ [])
    ∷ ui.dom.element "li" [] (ui.dom.text "bread" ∷ [])
    ∷ [])
  ∷ []
compiled-todos-write = refl

-- Two counters side by side. Each text is a hole whose reader reads only
-- its own cell, so incrementing the first counter reruns its hole alone.
-- The cells sit at positions 0 (second) and 1 (first), and the holes of
-- the two texts at 2 and 3.
pair-view : ∀ {R} → Cell R ℕ → Cell R ℕ → View R ready never flow
pair-view m n =
  element div [] [] (show (decimal <$> observe m) ∷ show (decimal <$> observe n) ∷ [])

pair-cells : Cells (ℕ ∷ ℕ ∷ [])
pair-cells = _≟ℕ_ ∷ _≟ℕ_ ∷ []

pair-only-a :
  log (sweep-after pair-cells (compile (pair-view (ref here) (ref (there here))))
    (run no-tasks (modify (ref here) suc) (0 , 0 , tt))
    (start pair-cells (compile (pair-view (ref here) (ref (there here)))) (0 , 0 , tt))) ≡
  2 ∷ []
pair-only-a = refl

------------------------------------------------------------------------
-- A keyed todo list whose items mount their own holes

-- The order cell lists the todos' ids, and each todo's text is a cell of
-- its own. A todo is keyed by its id.
todo-items : ∀ {R} → Cell R (List ℕ) → (ℕ → Cell R String) → View R ready never flow
todo-items order label =
  element ul [] []
    ( for _≟ℕ_ (λ i → i) (observe order)
        (λ i → element li [] [] (show (observe (label i)) ∷ []))
    ∷ [])

-- The order sits at position 0 and the three texts at 1, 2 and 3.
todo-text : ℕ → Ref (List ℕ ∷ String ∷ String ∷ String ∷ []) String
todo-text 0 = ref (there here)
todo-text 1 = ref (there (there here))
todo-text _ = ref (there (there (there here)))

todo-store : Cells (List ℕ ∷ String ∷ String ∷ String ∷ [])
todo-store = list-eq _≟ℕ_ ∷ _≟ˢ_ ∷ _≟ˢ_ ∷ _≟ˢ_ ∷ []

todo-template : Template (List ℕ ∷ String ∷ String ∷ String ∷ []) ready
todo-template = compile (todo-items (ref here) todo-text)

-- The first mount gives the todos 0, 1 and 2 the nodes 0, 1 and 2.
todos-mounted : State todo-store todo-template
todos-mounted =
  start todo-store todo-template ((0 ∷ 1 ∷ 2 ∷ []) , "milk" , "eggs" , "bread" , tt)

todo-node : State todo-store todo-template → List (Entry ℕ)
todo-node st = entries (Table.members (fst (tables st)))

todos-nodes : todo-node todos-mounted ≡ (0 ↦ 0) ∷ (1 ↦ 1) ∷ (2 ↦ 2) ∷ []
todos-nodes = refl

-- Editing the second todo writes its own cell. The list's reader did not
-- read that cell, so it does not rerun; each item sweeps its own graph,
-- and only the item at node 1 reruns a hole: its text, at position 4 of
-- its graph. The list itself has no hole in the static graph.
edit-second : Action (Ref (List ℕ ∷ String ∷ String ∷ String ∷ [])) ⊤
edit-second = set (todo-text 1) "oat milk"

todos-edit-reruns : reruns todo-store todo-template no-tasks edit-second todos-mounted ≡
  item-reran 1 (4 ∷ []) ∷ []
todos-edit-reruns = refl

todos-edit-static :
  log (sweep-after todo-store todo-template
    (run no-tasks edit-second ((0 ∷ 1 ∷ 2 ∷ []) , "milk" , "eggs" , "bread" , tt))
    todos-mounted) ≡ []
todos-edit-static = refl

todos-edited :
  output todo-store todo-template (act todo-store todo-template no-tasks edit-second todos-mounted) ≡
  ui.dom.element "ul" []
    ( ui.dom.element "li" [] (ui.dom.text "milk" ∷ [])
    ∷ ui.dom.element "li" [] (ui.dom.text "oat milk" ∷ [])
    ∷ ui.dom.element "li" [] (ui.dom.text "bread" ∷ [])
    ∷ [])
  ∷ []
todos-edited = refl

-- Reordering writes the order cell, so the list reruns its reader and
-- reconciles its items by key: every todo keeps its node.
reorder : Action (Ref (List ℕ ∷ String ∷ String ∷ String ∷ [])) ⊤
reorder = set (ref here) (2 ∷ 0 ∷ 1 ∷ [])

todos-reorder-reruns : reruns todo-store todo-template no-tasks reorder todos-mounted ≡
  relisted ∷ []
todos-reorder-reruns = refl

todos-reordered-nodes :
  todo-node (act todo-store todo-template no-tasks reorder todos-mounted) ≡
  (2 ↦ 2) ∷ (0 ↦ 0) ∷ (1 ↦ 1) ∷ []
todos-reordered-nodes = refl

todos-reordered :
  output todo-store todo-template (act todo-store todo-template no-tasks reorder todos-mounted) ≡
  ui.dom.element "ul" []
    ( ui.dom.element "li" [] (ui.dom.text "bread" ∷ [])
    ∷ ui.dom.element "li" [] (ui.dom.text "milk" ∷ [])
    ∷ ui.dom.element "li" [] (ui.dom.text "eggs" ∷ [])
    ∷ [])
  ∷ []
todos-reordered = refl

-- After the reorder, an edit is local again: the second todo still owns
-- node 1, now shown third.
todos-reordered-edit :
  reruns todo-store todo-template no-tasks edit-second
    (act todo-store todo-template no-tasks reorder todos-mounted) ≡
  item-reran 1 (4 ∷ []) ∷ []
todos-reordered-edit = refl
