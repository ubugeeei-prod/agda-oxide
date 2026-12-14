# UI

`ag2o-ui` is a declarative UI without a virtual DOM, after Solid's compiled
templates. A view is a typed description over the nodes of a signal graph
from `ag2o-signals`. Rendering builds the DOM tree once; afterwards the
change mask of each sweep alone selects the text nodes, attributes and
subtrees to patch. [Decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md)
describes the architecture.

| Module | Contents |
| --- | --- |
| `ui.availability` | `Availability` with `_⊔_`, and `Environment` |
| `ui.wire` | JSON-like data and `Serial`, with a round-trip law per instance |
| `ui.core` | The typed core: cells, signals, actions, tasks, server functions, components and views |
| `ui.core_examples` | The components of the design notes and their first renders, checked by both checkers |
| `ui.ssr` | The first render, server pages, hydration, and the stream with failures and error boundaries |
| `ui.compile` | A view compiled to a signal graph and a template, and its agreement with `ui.ssr` |
| `ui.keyed` | Keyed reconciliation of a list view, and the proof that a kept key keeps its node |
| `ui.generation` | Generations of asynchronous work, boundary commits, and submissions |
| `ui.optimistic` | Optimistic layers: replay, folding, rejection and rebasing |
| `ui.dom` | The untyped DOM and structural patches |
| `ui.html` | Tags with content models, attributes with value types, events with payloads |
| `ui.view` | Views, `render`, update plans and the no-VDOM theorem |
| `ui.agdax` | The JSX-like surface |
| `ui.mount` | A runtime and its DOM, updated batch by batch |
| `ui.resource` | Resources and Suspense boundaries |
| `ui.examples` | A counter and a Suspense boundary, run by both checkers |

## The typed core

`ui.core` follows the owner's design in
[decision 1332](../../../.x/decisions/1332_typed_declarative_ui.md):

```agda
counter : ClientView
counter = do
  count ← signal 0
  let doubled = computed count (λ n → n * 2)
  return
    (element div (attr class (constant "counter") ∷ []) []
      ( element p [] [] (text "Count: " ∷ show (decimal <$> observe count) ∷ [])
      ∷ element p [] [] (text "Doubled: " ∷ show (decimal <$> doubled) ∷ [])
      ∷ element button [] (on click (λ _ → modify count suc) ∷ [])
          (text "Increment" ∷ [])
      ∷ []))
```

The module takes the type of the server's backend. Both checkers reject
these, with the errors shown:

| Code | Error |
| --- | --- |
| A `ClientView` that shows `async (observe n) fetch` outside `suspense` | `View R mayWait … !=< View R ready never flow` |
| The same view inside `suspense` but outside `catch` | `View R ready (faults false true false) … !=< View R ready (faults false false false) flow`: the row `only network` is not `never` |
| `fetch` in a task of type `Task never String` | No instance of `network ∈ᶠ never` |
| The profile body declared `Component client mayWait (only rejected) flow` | `… (faults false true false) … !=< … (faults true false false) …` |
| `query` in a `ClientView` | `Prog R (setup server) … !=< Prog R (setup client) …` |
| `signal` in a `Component server ready flow` | `Prog R (setup client) … !=< Prog R (setup server) …` |
| `expose "f" (λ f → return (f 1))` for a `Remote (ℕ → ℕ) ℕ` | No instance of `Serial (ℕ → ℕ)` |

`react e h` is the handler of the event `e`. An event without a payload
(`click`, `focus`) takes an action, and an event with one takes a function of
it, so `react input-event (set query)` receives the text of an input.
`debounce n s` follows `s` after `n` milliseconds of quiet. It is asynchronous,
so `async (debounce 200 (observe query)) search` needs both boundaries, as
the `search` example shows. The markup of
[decision 1352](../../../.x/decisions/1352_html_syntax.md) elaborates
`onInput={set query}` to that `react`.

`for eq key s f` is a list view keyed by `key`, whose keys `eq` decides. When
the list changes, `ui.keyed.reconcile` gives each item whose key was shown
before that key's node, and `keeps-nodes` proves that every key present in
both the old and the new list keeps its node. The markup
`<For each={s} key={key} by={eq}>{f}</For>` elaborates to it.

`ui.core` uses `--erasure`, so a module that imports it needs the flag too:
Agda treats `--erasure` as infective. The fault and kind indices of signals,
properties, views and children are erased, and so are the instance proofs
about tags and kinds. Compiled code does not keep them. The availability
index stays, because the first render in `ui.ssr` decides by it whether a value
may still be waiting.
[Decision 1356](../../../.x/decisions/1356_ui_core_erased_indices.md) lists
the constructor layouts.

A task's type names the errors it may fail with: `Task (only network)
User` may fail only with a network error. Its row is erased. `fetch`,
`call` and `failed` each need their error's name in the row (`network`,
`remote`, `rejected`), so a task that fetches without saying so is a type
error. An asynchronous signal fails with its task's errors, and so does
every view built from it, through `_∪_` on the rows. `suspense` handles
waiting and `catch` (the error boundary) handles failure; the same
component with the heading inside both checks. `never` is the empty row,
`only e` a single error, and `mayFail` every error.

`try e t` handles the error `e` inside a task: a failure named `e` becomes
`left message`, and the task's row loses `e` and nothing else
(`∖-removes`, `∖-keeps`, `∖-within`). `handled s on-error on-value` shows
the message or the result with `switch` and `each`. `ui.core_examples`
has a profile that handles its network error this way and needs no
`catch`.

`ui.ssr` gives a failure a name (`rejected`, `network` or `remote`) and a
message, and a `Status` may be `failed`. The first render never fails. The
server's stream (`stream`) takes a host's answers for the tasks of
asynchronous signals: a Suspense boundary shows its fallback while its
content waits, a failure passes through it, and the nearest `catch` shows
its fallback. `fetching net` is a host that runs tasks, fetching through
`net`. `ui.core_examples` streams the profile with a host that fetches the
user and with one that is offline.

## Compiled views

`ui.compile` instantiates a view's references with references into a store
of cells (`Ref Γ`) and compiles the view to a `Template`: its static
structure, with a hole wherever it reads a signal. Each hole is a computed
node of a `signals.dynamic` graph over the cells. Its reader follows the
first render and reads a cell only when the render reaches it, so a switch
reads the branch it shows and a list the items it has. An action writes
the cells, and one sweep reruns only the holes that read a cell that
changed. `branch` keeps both branches of a switch compiled, and a nested
component is a region whose whole fragment a hole holds. A list or a keyed
list is a `listing`: the runtime keeps a table beside the graph, and each
of its items mounts its own compiled template and graph under a key and a
DOM node. The list reruns its reader only when a cell it read changed, and
then reconciles its items with `ui.keyed.reconcile`, so a key that stays
keeps its node. Otherwise each item sweeps its own graph. `start-agrees`
and `trace-agrees` prove the output equal to `ui.ssr`'s render of the view
at the current cells, initially and after every action of any trace.
`ui.core_examples` runs the compiled counter, two counters of which an
increment reruns one hole, and a keyed todo list in which editing a todo
reruns only that item's hole and reordering keeps every node.

## agdax

```agda
counter-view : View counter live flow
counter-view =
  ⟨ div ∣ class ≔ "counter" ⟩
    ⟨ p ⟩ text "Count: " ∙ show here decimal ⟨/ p ⟩ ∙
    ⟨ button ∣ class ≔ "increment" & on click ⇒ (λ _ → increment) ⟩
      text "+"
    ⟨/ button ⟩
  ⟨/ div ⟩
```

`k ≔ v` sets a fixed attribute, `k ⇐ x` binds one to the signal node `x`,
and `on e ⇒ h` adds a handler that returns the writes of one batch. `_&_`
separates attributes and `_∙_` separates children; a single attribute or
child needs no separator. `⟨ t ⟩ … ⟨/ t ⟩` has no attributes, and a void
element is written `⟨ input ∣ … /⟩`. Each of these is a type error:

| Code | Rejected because |
| --- | --- |
| `⟨ div ⟩ … ⟨/ p ⟩` | `p` is not a constructor of `Close div` |
| `⟨ p ⟩ ⟨ div ⟩ … ⟨/ div ⟩ ⟨/ p ⟩` | No instance of `flow ⊑ phrasing`: a paragraph holds phrasing content |
| `⟨ ul ⟩ ⟨ p ⟩ … ⟨/ p ⟩ ⟨/ ul ⟩` | A list holds list items |
| `⟨ input ⟩ … ⟨/ input ⟩` | `input` has no closing tag |
| `⟨ div ∣ href ≔ "/" ⟩` | `href` is an attribute of `a` only |
| `⟨ button ∣ disabled ≔ "yes" ⟩` | `disabled` takes a `Bool` |

## Theorems

| Name | Statement |
| --- | --- |
| `plan-correct` | For a sound change mask, patching the old rendering with the plan gives the new rendering |
| `render-fixed` | A fixed view, such as a list item, renders the same tree in every environment |
| `update-shown`, `dispatch-shown` | After any batch the mounted DOM is the view rendered afresh from the current values |
| `boundary-consistent` | A mounted Suspense boundary shows its fallback exactly while its resource is pending |
| `compiled` | A compiled template filled from its holes and its lists' items renders what `ui.ssr` renders for the view at the same cells, when every table agrees with the cells |
| `start-agrees`, `trace-agrees` | The compiled view first shows `ui.ssr`'s render of the initial cells, and after every action of any trace the render of the cells the actions wrote |
| `act-consistent`, `hole-kept` | One sweep per action keeps the graph and its recorded reads equal to evaluation from scratch, and a hole whose change bit is clear keeps its fragment |
| `act-log`, `hole-not-rerun` | An action reruns exactly the holes whose last reads changed, and a hole none of whose reads changed is not rerun |
| `refresh-live` | Refreshing the lists after an action keeps every table and every mounted item consistent with the new cells |
| `list-quiet`, `item-reruns` | A list reruns its reader only if a cell it read changed; otherwise each item reruns exactly the holes whose reads changed |
| `list-reconciled`, `list-keeps-nodes` | A list that reruns gives its items `reconcile`'s entries, so a key shown before and after keeps its node |
| `drawn`, `signal-read` | A hole's reader gives what the first render gives |
| `stream-first`, `stream-page-first` | The first render is the stream before any task answers; so is a served page |
| `stream-named` | If the host fails tasks only with errors named in `E`, every failure in the stream is named in `E` |
| `catch-fallback`, `suspense-fails`, `suspense-waits` | An error boundary whose content failed shows its fallback; a Suspense boundary passes a failure on and shows its fallback while its content waits |
| `stream-within` | With an honest host, a view fails only with errors its row names (erased proof) |
| `never-fails`, `catch-never-fails`, `client-never-fails` | With an honest host, a view of row `never` never fails, so neither does an error boundary or a `ClientView` (erased proofs) |
| `fetching-honest` | `fetching net` fails a task only with a name in the task's row, including handled tasks (erased proof) |
| `∖-removes`, `∖-keeps`, `∖-within` | Handling `e` removes `e` from a row, keeps every other name, and adds none |
| `island-agrees` | The server renders a client island exactly as the client's first render does |
| `hydration-correct` | Hydrating the server's tree gives the tree of a client mount and creates no node |
| `no-stale-commit` | A result of an older generation changes nothing |
| `no-mixed-commit` | A boundary commits the two results of one generation, never a new value with an old one |
| `refetch-keeps`, `first-load` | A refetch keeps the committed tree; the first load shows the fallback |
| `no-double-submit` | While a request is in flight, pressing again sends nothing |
| `no-layers`, `fold-keeps`, `fold-earliest` | With no layers a target shows its base; folding never changes what it shows; a layer that settles early waits for the earlier ones |
| `rollback` | Rejecting a layer right after it began restores what the target showed |

## Checker gaps

Ag2O cannot resolve an overloaded constructor name when one candidate has
an instance argument and the expected type is still unknown, as in
`cong (λ v → text v) p` with both `ui.dom.text` and `ui.view.text` in
scope. Agda postpones the choice until the goal fixes the type. The modules
qualify `ui.dom.text` and `ui.dom.element` there. The minimal reproduction
is in the decision record.
