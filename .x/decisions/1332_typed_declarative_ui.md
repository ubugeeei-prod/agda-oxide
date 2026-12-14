# A typed declarative UI stack in Agda

The project owner asked for Agda libraries for a browser UI that runs on a
Wasm or JavaScript target: fast signals after alien-signals, a JSX-like
surface ("agdax"), no virtual DOM, strong types with proofs beside the
code, the asynchronous models of Solid and React, StyleX-like styles,
[mreact](https://github.com/ubugeeei/mreact)'s typed hooks, validation
combinators, a file-system router, hot module replacement, a fast test
runner and a browser mode. The libraries are coverage targets of Ag2O, and
the owner wants the playground of `apps/website` written with them in the
end. This record fixes the architecture of the pure, typed core and the
designs of the parts that need the JavaScript and Wasm backend.

The libraries follow [decision 1328](1328_agda_libraries.md): one
directory per library under `lib/agda/`, `--safe --without-K`, and both
checkers on every module.

## One executable model per layer

Every layer is an Agda program that both checkers evaluate, with its
properties proved beside it. Nothing is postulated. A layer's runtime state
is an explicit value threaded through its operations, so the backend can
compile a store-passing function to code that mutates one store in place.

| Library | Layer | Depends on |
| --- | --- | --- |
| `ag2o-signals` | Reactive graph, batches, effects, disposal | prelude |
| `ag2o-ui` | Typed DOM, views, update plans, agdax, resources and Suspense | prelude, signals |
| `ag2o-styles` | Typed atomic styles, merge, static extraction | prelude |
| `ag2o-validation` | Applicative validation that accumulates errors | prelude |
| `ag2o-router` | File-tree routes, typed parameters, matching | prelude |

## Signals: a topologically ordered graph swept once per batch

Alien-signals keeps a graph of signals, computed values and effects. A
write marks dependants dirty (push), and a read recomputes a dirty computed
value only if one of its sources' versions moved (pull). A computed value
that recomputes to an equal value does not notify its own subscribers.

`signals.graph` models the graph as a list of nodes, oldest first. A source
node holds a written value; a computed node names its dependencies as typed
references to earlier nodes and a function of their values. References can
only point backwards, so every graph is acyclic by construction and its
declaration order is a topological order. Each node also carries a
decision procedure for equality, which plays the role of alien-signals'
`!==` check.

The specification is `eval`, which computes every node from scratch. The
implementation is `propagate`: a batch is a patch with at most one pending
write per source, and one sweep from the oldest node to the newest marks a
node changed when its new value differs from the cached one and recomputes a
computed node only when a dependency changed. The sweep records the
positions it recomputes in a log. The versions of alien-signals become the
change mask of a sweep: within one batch a node's version moves at most
once, and the mask records whether it moved.

Proved properties:

* Glitch freedom (`sweep`): after a batch every node holds `eval` of the new
  sources, and the change mask is exact. No computed value can observe a mix
  of old and new inputs.
* Efficiency (`log-demand`, `demanded-moved`, `undemanded-same`): a computed
  node recomputes exactly when a dependency's value changed, and an empty
  batch recomputes nothing (`quiet-log`).
* Topological order and at most once (`ordered`, `position-below`): the log
  ascends strictly, so no node runs twice in a batch and every node runs
  after the nodes it reads.
* Batching (`batch-equivalent`, `last-write-wins`, `read-after-write`): one
  sweep over two batches combined leaves the same values as two sweeps.

`signals.runtime` adds effects. An effect reads a list of nodes and turns
their values into a command for the host, such as a DOM operation. The
runtime stores the sources, the cache, the effects with their ids, the
subscription links between effects and nodes, and the next fresh id. A
commit sweeps a batch and then runs every effect with a changed dependency
once, in subscription order; disposal removes the effect and all of its
links. Proved: every operation keeps the cache equal to `eval` and the link
table equal to the dependencies of the live effects (`*-well-formed`);
effects run against the fresh values (`commit-reads-fresh`) and at most
once per commit (`commit-once`); a disposed effect leaves no link
(`dispose-gone`) and never runs again after any sequence of later
operations (`gone-forever`, `disposed-silent`).

The model is eager where alien-signals is lazy: a computed node with no
observing effect is still recomputed when a dependency changes. Laziness is
the next refinement: a node gets a third state, stale, and a read pulls the
stale nodes below it. The invariant becomes "every clean node agrees with
`eval`", and `sweep` becomes the special case in which every node is
observed.

## UI: views compile to update plans, not to a virtual DOM

Solid compiles JSX into a DOM template and a set of fine-grained effects,
each bound to one text node or attribute. Nothing is diffed: a signal
change runs exactly the effects that read it. `ag2o-ui` follows that model.

* The DOM model is typed. Tags, attributes and events are indexed so that
  an attribute that a tag does not have, an attribute value of the wrong
  type, a child in a content model that forbids it, or a child on a void
  element is a type error.
* A view is a typed description over a signal context: static elements and
  text, text and attributes bound to signal nodes, and conditional
  switches. `render` gives the DOM tree of a view for an environment of
  signal values. `plan` gives, from a change mask, the list of DOM
  operations at fixed paths that bring the old tree up to date: set a text,
  set an attribute, or replace a switched subtree.
* No-VDOM correctness: for a sound change mask, applying `plan` to the old
  rendering equals rendering the new values from scratch. With the
  signals theorems, a whole event (handler writes, sweep, plan) keeps the
  mounted DOM equal to a fresh render.

Async follows Solid's resources and React's Suspense. A resource is a
signal whose value is `pending`, `ready a` or `failed e`; the backend writes
it when the promise settles. A Suspense boundary is a switch on resource
states that shows its fallback exactly while a resource it reads is pending.
Because the boundary is just another switch, the same correctness theorem
covers fallback and content changes. React's transitions keep the previous
content visible while a new value is pending; that is a boundary that
reads the latest ready value instead of the pending one, a computed node
over the resource and its own previous value, recorded below as an open
question.

mreact's insight carries over. It types React hooks as an indexed monad over
the list of hook slots, so a hook inside a conditional is a type error,
while `use` and `suspense` have the identity index and may appear anywhere.
In a signal-based model, components run once, so the slot list becomes the
signal context itself: creating a signal or a computed value extends the
context, and a view is typed by the context it reads. Reading a resource
inside a view does not extend the context, which is the identity index of
`use`.

### agdax

Agda's mixfix operators give a JSX-like surface without a syntax
extension:

```agda
counter : View Γ flow
counter =
  ⟨ div ∣ class ≔ "counter" ⟩
    ⟨ p ∣ ∅ ⟩ text "Count: " ∙ show count ⟨/ p ⟩ ∙
    ⟨ button ∣ on click ⇒ increment ⟩ text "+" ⟨/ button ⟩
  ⟨/ div ⟩
```

The closing tag is checked: `⟨/ t ⟩` is a constructor of a family indexed
by the opening tag, and both checkers resolve the overloaded constructor
name `div` from the expected type. A closing tag that differs from the
opening one is a type error. The details live in the `ui.agdax` module.

## Styles, validation and routes

* StyleX compiles each style property and value into one atomic class,
  merges styles so that the last declaration of a property wins, and
  extracts the stylesheet at build time. `ag2o-styles` types each property's
  values, resolves a list of styles into at most one value per property,
  maps the result to a class list in a fixed property order, and extracts
  the rules of a module statically.
* `ag2o-validation` is the applicative validation of the Haskell
  `validation` package: independent checks accumulate all their errors,
  dependent checks short-circuit. The applicative laws are proved, and
  checks parse into refined values.
* `ag2o-router` derives routes from a file tree in the style of Next.js and
  SvelteKit file routes: `index`, static names, `[param]` and `[...rest]`.
  Each route has a type of parameters computed from its segments, and the
  matcher returns a value of that type.

## Designs that wait for the backend

Hot module replacement, the test runner and the browser mode need compiled
code. Their designs are fixed now so that the pure libraries already
provide what they need.

* Hot module replacement replaces a module's code while keeping the signal
  store. The store is typed by the graph's context, so a replacement module
  with a new context comes with a typed migration `Env Γ → Env Δ`; the
  default migration keeps the values of nodes whose name and type are
  unchanged and evaluates the rest afresh. Because `eval` defines every
  computed value, only source values need migrating, and the migrated
  runtime is well-formed by construction: start it with the migrated
  sources.
* The test runner has an Agda side and a host side. A test is a value: a
  name and either a closed equality that the checker proves by evaluation
  (the `examples` modules are such tests already) or a property over
  generated inputs that the compiled code runs. The runner executes the
  compiled test values in parallel on workers and reports by name.
* Browser mode runs the same test values in a real browser through the
  existing Playwright setup, against the compiled UI code, and compares the
  DOM with `render` of the same view: the theorem's equality becomes a
  runtime check of the backend.

## Writing the playground in Agda

The end target is the playground under `apps/website/playground/src/`,
compiled by the backend and talking to the existing Wasm checker worker and
Monaco through typed foreign bindings. Each TypeScript module maps to an
Agda component or library module:

| TypeScript module | Agda replacement |
| --- | --- |
| `main.ts` | An application module that creates the signal store and mounts the view |
| `checker.ts` | A typed worker protocol: requests and replies as Agda data, the check state as a signal |
| `status_readout.ts` | A component bound to the check-state signal; `summarize` as a pure function |
| `diagnostics_view.ts` | A list view over the diagnostics signal |
| `outline_view.ts` | A list view over the symbols signal |
| `inspector_tabs.ts` | A tabs component: the selected tab as a signal, `aria-selected` and `hidden` bound to it |
| `examples_menu.ts` | A component with the open state and filter text as signals and one visibility binding per entry |
| `example_catalog.ts`, `example_labels.ts`, `examples.ts` | Pure data and functions, checked in Agda |
| `share_link.ts`, `document_file.ts` | Pure encoders and decoders with round-trip proofs |
| `input_method.ts`, `input_method_view.ts` | The abbreviation table and translation as pure functions; a reference view |
| `editor.ts`, `agda_language.ts`, `themes.ts`, `document_navigation.ts` | Foreign bindings to Monaco, kept in TypeScript at first |

The migration keeps the site working at every step:

1. Pure functions move first (`summarize`, catalog grouping, share links,
   input method). The TypeScript modules call the compiled Agda functions,
   and the existing unit tests check them.
2. One panel at a time moves to an Agda component behind a switch in
   `main.ts` (a query parameter at first): the status readout, then the
   diagnostics and outline panels, the inspector tabs and the examples
   menu. The existing Playwright tests in `playground/browser_test.js` run
   against both versions and are the parity check. A panel switches over
   when its tests pass in both modes.
3. The application shell moves last. Monaco stays behind foreign bindings.

## Evidence

Check times are measured on the shared development machine with warm
interface files for the prelude; see each library's README for the
current figures.

| Module | Pinned Agda 2.8.0 | Ag2O |
| --- | --- | --- |
| `signals.graph` | 1.9 s | 0.05 s |
| `signals.runtime` | 3.8 s with its imports | 0.14 s with its imports |

## Open questions

* Lazy computed nodes (alien-signals' pull phase) and dynamic dependency
  tracking, where a computed node's dependency list changes between runs.
* Keyed list reconciliation (Solid's `For`). The first model replaces a
  list's children when the list signal changes.
* Transitions: showing the previous content while a new resource value is
  pending needs a computed node that reads its own previous value, which
  `eval` does not define. A history-indexed specification is needed.
* Ag2O does not resolve `depend:` yet; the checks pass `--include` for each
  dependency, as [decision 1328](1328_agda_libraries.md) records.
