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

## Motivation: the owner's design

The owner's design notes are the baseline for this lane. The text below is
an English summary of the notes; every code block is the owner's, unchanged.

Integrate Solid's fine-grained reactivity, Vue Vapor's compilation strategy, React Server Components and the owner's Composed Async RFC (https://github.com/vuejs/rfcs/pull/822) on top of Agda's dependent types. The Elm Architecture is optional; the default style is signal-based.

### 1. Counter

```jsx
Counter : Client View
Counter = do
  count ← signal 0

  let doubled = computed count λ n → n * 2

  html⟦
    <div class="counter">
      <p>Count: {count}</p>
      <p>Doubled: {doubled}</p>

      <button onClick={modify count suc}>
        Increment
      </button>

      <button onClick={set count 0}>
        Reset
      </button>
    </div>
  ⟧
```

- Component initialisation runs once at mount.
- Updates follow signal dependencies.
- No virtual DOM; individual DOM nodes update without re-rendering.
- Subscriptions are disposed automatically on unmount.
Execution model close to Solid.

### 2. Signal types: separate reading and writing

```agda
Signal : Set → Set
Cell   : Set → Set
Action : Set → Set
Client : Set → Set

signal   : A → Client (Cell A)
observe  : Cell A → Signal A
set      : Cell A → A → Action ⊤
modify   : Cell A → (A → A) → Action ⊤
map      : (A → B) → Signal A → Signal B
combine  : (A → B → C) → Signal A → Signal B → Signal C
```

`Cell` is the writable source; inside JSX `observe` is inserted automatically.
Idiom brackets compose reactive values: `let total = ⦇ _*_ price quantity ⦈`.
Do NOT expose `read : Signal A → A` as a pure function (time-varying reads break equational reasoning). Current-value reads live in an effect: `sample : Signal A → Action A`.

### 3. Async signals (Composed Async)

```jsx
UserProfile : Client View
UserProfile = do
  userId ← signal 1
  let user    = async userId fetchUser
      name    = User.name <$> user
      avatar  = User.avatar <$> user
      heading = formatName <$> name
  html⟦
    <button onClick={modify userId suc}>Next User</button>
    <Suspense fallback={<Skeleton />}>
      <article>
        <img src={avatar} />
        <h1>{heading}</h1>
      </article>
    </Suspense>
  ⟧
```

`fetchUser : ℕ → Task User`. If `user` is pending, `name`, `avatar` and `heading` are pending too; async joins the reactive graph and propagates state to the leaf consumers (no manual loading/error/Maybe cells). References: Composed Async RFC #822, Solid's Loading.

### 4. Type-checked Suspense

```agda
data Availability : Set where
  ready   : Availability
  mayWait : Availability

Signal : Availability → Set → Set
map     : ∀ {p A B} → (A → B) → Signal p A → Signal p B
async   : ∀ {p A B} → Signal p A → (A → Task B) → Signal mayWait B
_⊔_     : Availability → Availability → Availability   -- ready ⊔ ready = ready, otherwise mayWait
combine : ∀ {p q A B C} → (A → B → C) → Signal p A → Signal q B → Signal (p ⊔ q) C
View    : Availability → Set
suspense : View ready → View mayWait → View ready
```

Rendering an async signal outside Suspense in a `Client (View ready)` component is a type error:

```text
Expected: View ready
Actual:   View mayWait

This expression depends on an asynchronous signal.
Consider wrapping it in <Suspense>.
```

A component may instead have type `Client (View mayWait)` and leave the boundary to the caller. Suspense acts like an effect handler for asynchrony. Extend with errors: `View : Availability → ErrorSet → Set`, `Suspense` handles pending, `ErrorBoundary` handles errors.

### 5. Server components — execution location in the type

```agda
data Environment : Set where
  server client : Environment
UI : Environment → Set → Set
Server = UI server
Client = UI client
queryDB : Query → Server Result
signal  : A → Client (Cell A)
focus   : Element → Action ⊤
```

```jsx
ArticlePage : ArticleId → Server Html
ArticlePage id = do
  article ← DB.findArticle id
  author  ← DB.findUser (authorId article)
  html⟦
    <main>
      <h1>{title article}</h1>
      <AuthorCard author={author} />
      <Markdown source={body article} />
      <LikeButton articleId={id} initial={likes article} />
    </main>
  ⟧

LikeButton : ArticleId → ℕ → Client View
LikeButton articleId initial = do
  likes ← signal initial
  html⟦ <button onClick={modify likes suc}>♥ {likes}</button> ⟧
```

Server-only code (e.g. the Markdown parser) is never shipped to the client; like RSC, server results plus client-component references are transferred. Using `DB.findUsers` inside `Client` is a type error (`Expected: Client (List User) / Actual: Server (List User)`); no `"use client"` string directives. The compiler also guarantees server-only dependencies are excluded from client artifacts.

### 6. Server functions

```agda
likeArticle : ArticleId → Server ℕ
like : Remote ArticleId ℕ
like = expose likeArticle
```

```jsx
LikeButton id initial = do
  likes ← signal initial
  let submit = do
        result ← call like id
        set likes result
  html⟦ <button onClick={submit}>♥ {likes}</button> ⟧
```

Compiler generates RPC for explicitly exposed server functions. Optimistic updates:

```agda
let submit = optimistic likes λ where
      .update → suc
      .run    → call like id
      .commit → identity
```

Immediate display update, commit on success, rollback on failure, multiple pending mutations rebased in order (Composed Async optimistic API). RPC boundaries require serialisable types; the server validates input and authorises.

### 7. Server components × async × Suspense

Server-side Suspense is a streaming SSR boundary (shell + skeletons first, then each boundary's HTML + client refs as data arrives; parallel DB queries). On the client the same Suspense manages async updates of the reactive graph:

| Situation | Behaviour |
|---|---|
| First load | show fallback |
| Refetch | keep current display |
| Several async dependencies | commit together once results of the same generation are ready |
| Stale request completes | discard |
| Error | propagate to ErrorBoundary |
| Nested Suspense | inner boundary handles independently |
| SSR | stream HTML progressively |

### 8. Suspense without a VDOM

From `<Suspense fallback={<Skeleton />}><h1>{name}</h1><img src={avatar} /></Suspense>` generate (conceptually) a boundary with direct DOM references and bindings (`bind(boundary, name, v => heading.textContent = v)`). When an async dependency is pending, the boundary holds that generation's DOM writes, so mixed states (new name + old avatar) never appear. Needs: DOM node references, reactive dependency graph, pending DOM writes, async generation tracking, lifecycle of dynamic regions. No VNode tree; `For` uses keyed reconciliation for reordering.

### 9. Compiler architecture in agda-oxide

```text
Agda + JSX → Lossless CST → Scope / Elaboration → Typed UI IR → Server / Client Partition
  → Server IR → Native / Wasm, Streaming HTML
  → Client IR → Reactive Graph IR → Wasm logic + DOM codegen → Browser
```

Typed UI IR (positioned like Vize's Disegno):

```ocaml
type operation =
  | Template of template
  | BindText of node_id * signal_id
  | BindAttribute of node_id * string * signal_id
  | Event of node_id * event * action_id
  | Branch of signal_id * block * block
  | For of signal_id * block
  | Suspense of block * block
  | ServerComponent of component_id
  | ClientComponent of component_id
  | ServerFunction of function_id

type reactive_node =
  | Source of value
  | Computed of expression
  | Async of task
  | Optimistic of mutation
  | Binding of dom_operation
```

Statically known dependencies are wired at compile time; only runtime-varying parts are tracked dynamically. Responsibilities: type checking/proofs — agx; server components — native/Wasm; state & computation — Wasm; signal graph — Wasm first (measure); DOM operations — generated JS; event delegation — JS; async IO — JS/host; Suspense scheduling — runtime; hydration — generated JS.

### 10. What only this framework can do

```agda
Component : Environment → Availability → ErrorSet → Set → Set
UserProfile : Component client mayWait NetworkErrors UserId
```

Properties to formalise (requires DOM/scheduler semantics and correspondence proofs to really guarantee):

```agda
noDoubleSubmit : ∀ (s : State) → Submitting s → ¬ CanSubmit s
noStaleCommit  : ∀ (g₁ g₂ : Generation) → g₁ < g₂ → Active g₂ → ¬ CanCommit g₁
hydrationCorrect : ∀ (m : Model) → hydrate (ssr m) m ≈ mount m
```

### References

Solid (fine-grained reactivity), Vue Vapor (no VDOM, compilation), Composed Async RFC #822 (async graph, optimistic updates), Server-Side Features RFC #825 (server/client separation), React Server Components, React Server Functions (typed RPC), Solid Loading, Agda Declarative GUIs (PPDP'18, https://eric.walkingshaw.net/files/pubs/2018/ppdp18-declarative-guis.pdf).

### Core types

```agda
Signal   : Availability → Set → Set
View     : Availability → Set
UI       : Environment → Set → Set
Task     : Set → Set
Remote   : Set → Set → Set
```

Everyday code should stay this small (`Client View` abbreviates `Client (View ready)`):

```jsx
Search : Client View
Search = do
  query ← signal ""
  let results = async (debounce 200 query) search
  html⟦
    <input value={query} onInput={set query} />
    <Suspense fallback={<Spinner />}>
      <Results items={results} />
    </Suspense>
  ⟧
```

"Looks like SolidJS, executes like Vapor, async like Composed Async, typed by Agda — with Wasm and Server Components on top."

## The typed core

`ui.core` implements the core types of the design notes. It is a deep
embedding, so a component is a value that interpreters can render, compile
or check.

* `Availability` (`ready`, `mayWait`) and `_⊔_` index signals, views and
  children. `async` produces a `Signal mayWait`, everything derived from it
  inherits `mayWait` through `_⊔_`, and only `suspense : View ready →
  View mayWait → View ready` turns a waiting view back into a ready one. A
  `ClientView` that renders an asynchronous signal outside a boundary
  fails with `View R mayWait … !=< View R ready flow` in both checkers.
* `Environment` (`server`, `client`) indexes setup. `signal` exists only in
  client setup and `query` and `await` only in server setup, so each is a
  type error in the other environment. A server page places client
  components with `island`.
* `Cell`, `Signal`, `Action` and `Task` keep reading and writing apart.
  There is no `read : Signal A → A`; `sample : Signal ready A → Action A`
  reads the current value in a handler. Idiom brackets work through `pure`
  and `_<*>_` on signals, whose result availability is `p ⊔ q`.
* `Remote A B` is built only by `expose`, which needs `Serial` instances
  for the argument and the result. `Serial` includes a round-trip law, and
  functions have no instance, so exposing a function-typed argument is a
  type error.
* Cell references are abstract: every type takes the representation `R` of
  references, and `Component e p k = ∀ {R} → UI R (View R p k) e`. This is
  parametric higher-order abstract syntax. An interpreter chooses `R`; a
  component can neither inspect nor forge a reference.
* Setup, handlers and tasks are one free monad, `Prog R φ B`, indexed by a
  phase. A single `_>>=_` function then serves `do` blocks of all three.
  Ag2O desugars `do` only when `_>>=_` is a function, not a constructor
  (gap below), and one function also avoids overloading the name.

The dynamic semantics that the proofs need are separate, typed models: the
signal graph of `signals.graph`, the update plans of `ui.view`, and the
generation and optimistic-update models that follow. Proving that a
compiled `ui.core` component refines those models is the end-to-end claim
for lane C's backend, and it is not made here.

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
  matcher returns a value of that type. A tree is well formed when no two
  pages have the same shape (a route without its parameter names), which
  is exactly the build error those routers report for `[id]` beside
  `[slug]` or `about` beside `about/index`. Two pages of one shape match
  the same paths, two pages of a well-formed tree never share a shape, and
  the resolver prefers fixed segments to parameters and parameters to
  catch-alls; it is sound and complete for the pages of the tree.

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

Every module is checked by pinned Agda 2.8.0 and by Ag2O in all four
evaluation modes. Times are wall-clock on the shared, loaded development
machine, from clean interface files for each library (the prelude's were
warm). Agda runs once per module; Ag2O checks a library's modules in one
request with `--jobs 1`, built from `main` at `c6e8c498`, and the figure is
the fastest of three runs.

| Library | Modules | Pinned Agda 2.8.0 | Ag2O |
| --- | --- | --- | --- |
| `ag2o-signals` | 3 | 19.8 s | 0.14 s |
| `ag2o-ui` | 14 | 41.2 s | 0.65 s |
| `ag2o-styles` | 3 | 4.2 s | 0.11 s |
| `ag2o-validation` | 1 | 0.9 s | 0.04 s |
| `ag2o-router` | 3 | 4.6 s | 0.11 s |

The examples modules evaluate the executable models (sweeps, renders,
server pages, resolvers) by `refl`, so both checkers run the code to
accept them.

## Plan for the owner's design

The libraries move to the design notes in small pushed increments:

1. The typed core (`ui.core`, `ui.availability`, `ui.wire`) with the
   Suspense, environment and serialization type errors. Done.
2. Error sets: `View : Availability → ErrorSet → Set`, with `suspense`
   discharging waiting and an error boundary discharging errors. Done as a
   two-point `Faults` index (`never`, `mayFail`) with `_∪_` on signals,
   props, children and views: `async` gives `mayFail`, and
   `catch : View ready never → View p ε → View p never` is the error
   boundary. Named error sets, such as `NetworkErrors`, refine `Faults`
   later without changing the shape of the types.
3. A server-rendering denotation of `ui.core` and `hydrationCorrect`
   against the DOM model of `ui.dom`. Done in `ui.ssr`: `render` gives a
   ready view a tree and a waiting view a status, `island-agrees` shows
   that the server renders a client island as the client's first render
   does, and `hydration-correct` that hydrating that tree equals a client
   mount and creates no node.
4. The generation model of Composed Async (RFC 822): only the latest
   generation commits (`noStaleCommit`), a boundary commits the writes of
   one generation together, a refetch keeps the committed tree, and a
   submit cannot start twice (`noDoubleSubmit`). Done in `ui.generation`
   as `no-stale-commit`, `no-mixed-commit`, `refetch-keeps` and
   `no-double-submit`, over a boundary of two asynchronous reads and a
   trace of events in any order.
5. Optimistic layers as RFC 822 specifies them: layers in invocation order,
   folding at the earliest layer, removal of a rejected layer only, and
   replay over a new base. Done in `ui.optimistic` (`fold-keeps`,
   `fold-earliest`, `rollback`).
6. `html⟦ … ⟧` as an Ag2O syntax extension behind an explicit option. It
   keeps the lossless tree invariant and elaborates to ordinary terms of
   `ui.core`, so files without the option are unaffected. Done, as
   [decision 1352](1352_html_syntax.md) records: a markup lexing mode with
   its lossless proof in `lex.agda`, a lossless `Concrete.Html` node,
   desugaring next to the idiom brackets, and accepted and rejected cases
   in `.x/fixtures/html_syntax/`, including a missing Suspense or error
   boundary.
7. The typed UI IR and reactive graph IR of section 9 are lane C's. This
   lane supplies the `ui.core` terms that the IR is generated from and the
   models that its correctness is stated against.

## `html⟦ … ⟧`: what the extension needed

A survey of the current lexer, parser and elaborator found three
boundaries that a parser-only extension cannot cross:

* Options. `{-# OPTIONS #-}` words are parsed in
  `agda-oxide/semantics/elab/options.ml`, and every unknown option is an
  error (`Unrecognized option: --html-syntax`). Ag2O has no options of its
  own yet. The opt-in therefore needs one new flag there. It changes only
  surface syntax, so it is neither infective nor coinfective.
* Names. Concrete nodes hold token indices, and the elaborator reads every
  name and literal back from the source bytes (`Session.text`,
  `Lex.literal`). No source token is spelled `element`, `text` or `_∷_`,
  and a text run is not a string token, so the parser cannot desugar
  markup into existing expression forms. In this repository `do` and idiom
  brackets are desugared in semantics too: `Operators.idiom` builds
  `pure` and `_<*>_` by name. A new concrete form must also be handled by
  every match over forms (`expression.ml`, `heads.ml`,
  `declaration_warnings.ml`, `generalization.ml`).
* Lexing. Markup needs a lexing mode: inside `html⟦ … ⟧`, `--` and a lone
  `"` in a text run are text, not a comment or a string. The safe model in
  `syntax/lex/lex.agda` decides how a token starts from its first byte
  alone (`begin : ℕ → S`); a mode needs `begin : S → ℕ → S`. That model is
  being proved by another lane.

The proposal, in the style of idiom brackets:

1. An Ag2O-only option `--html-syntax` in `options.ml`. Without it,
   `html⟦` stays one name token, as it is today.
2. A lexing mode, entered at `html⟦` only when the option is set, that
   tiles the block into markup tokens: `<`, `</`, `/>`, `>`, tag and
   attribute names, `=`, quoted values, text runs, and `{ … }` holes that
   lex as ordinary Agda. Every byte stays in a token, so the lossless and
   tiling properties extend to the block once `begin` takes the mode.
3. A lossless `Concrete.Html` node with elements, attributes, text and
   holes. The parser reports mismatched and unclosed tags and unclosed
   holes with their token ranges.
4. Desugaring next to `Operators.idiom`, by name, with the names in scope
   and an error such as "`element` must be in scope to use html syntax":

   | Markup | Term |
   | --- | --- |
   | `<t a="v" b={e} onClick={h}> c₁ … cₙ </t>` | `element t (attr a (constant "v") ∷ attr b (e) ∷ []) (on click (λ _ → h) ∷ []) (c₁ ∷ … ∷ cₙ ∷ [])` |
   | `<t … />` | `void t (…) (…)` |
   | a text run | `text "…"`, trimmed at line breaks as in JSX |
   | `{e}` as a child | `show (e)` |
   | `<Suspense fallback={f}> c </Suspense>` | `suspense (f) (c)` |
   | `<Comp x={e} … />` | `nested (Comp (e) …)`, attributes in source order |

   A missing boundary is then the ordinary `View … mayWait … !=< View …
   ready …` error, positioned on the element, and the desugaring can add
   the hint "This expression depends on an asynchronous signal. Consider
   wrapping it in <Suspense>."

The terms the table produces for the counter and Suspense examples were
written by hand and checked with Ag2O; without `suspense` they fail with
the expected error. Steps 1, 3 and 4 change `agda-oxide/semantics/`, and
step 2 changes the lexer's safe model, so they wait for the owner and the
syntax proof lane to agree. Files that use the syntax will be checked by
Ag2O only, as owned feature cases, because pinned Agda has no such
syntax.

## What lane C needs from this lane

* The source of truth for compilation is the `ui.core` term of a
  component: `Prog R φ B` for setup, handlers and tasks, `Signal R p A`,
  and `View R p k`. The constructors map onto section 9's IR: `element` and
  `text` to `Template`, `show` to `BindText`, `attr` with a non-constant
  signal to `BindAttribute`, `on` to `Event`, `switch` to `Branch`, `each`
  to `For`, `suspense` to `Suspense`, `island` to `ClientComponent`; the
  `Signal` constructors to `Source` (`observe`), `Computed` (`map`,
  `combine`) and `Async` (`async`); `layer` to `Optimistic`.
* The backend compiles a component by instantiating `R` with its own cell
  references; parametricity keeps components from depending on them.
* A `Remote` carries its `Serial` instances, so the RPC stub encodes with
  `encode` and the server decodes with `decode`; the round-trip law holds
  for every instance.
* The models a compiled runtime must agree with: `signals.graph` and
  `signals.runtime` (batches, effects, disposal), `ui.view` and `ui.mount`
  (update plans), `ui.generation` (generations and boundary commits),
  `ui.optimistic` (layers) and `ui.ssr` (first render and hydration).
  Browser mode can check a compiled component's DOM against `ui.ssr` and
  `ui.view` renders.

## Checker gaps

Each reproduction is accepted by pinned Agda 2.8.0 and rejected by Ag2O.
The libraries avoid the construct; none of them changes the checker.

An overloaded constructor is not resolved when one candidate has an
instance argument and the expected type is not yet known. Agda postpones
the choice until the goal fixes the type of the lambda. `ui.view` qualifies
`ui.dom.text` and `ui.dom.element` where this arises.

```agda
module ambiguous_lambda_body where

open import Agda.Builtin.Equality using (_≡_; refl)

data A : Set where
  c : A → A
  z : A

data Ok : Set where
  instance ok : Ok

data B : Set where
  c : ⦃ _ : Ok ⦄ → B → B
  z : B

cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Agda resolves the overloaded `c` once the goal fixes the type of the
-- lambda to A → A.
test : (x : A) → c x ≡ c x
test x = cong (λ v → c v) refl
```

Ag2O checks a clause's right-hand side in the context of the case tree, not
of the clause. After an earlier clause matched `refl : c ≡ c′`, a pattern
lambda that matches `refl` on a pair equation in a later clause meets the
reflexive equation `c = c` and is rejected without K. `styles.atomic` uses
`cong fst` and `cong snd` instead.

```agda
{-# OPTIONS --without-K #-}
module pair_injectivity where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data ⊥ : Set where

data Dec (P : Set) : Set where
  yes : P → Dec P
  no : (P → ⊥) → Dec P

data C : Set where
  a b : C

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

-- The second clause is checked on its own: `c` and `c′` stay distinct, and
-- the pattern lambda decomposes the pair equation into c ≡ c′ and p ≡ p′.
pair : ∀ {c c′ p p′ : C} → Dec (c ≡ c′) → Dec (p ≡ p′) →
  Dec (_≡_ {A = C × C} (c , p) (c′ , p′))
pair (yes refl) (yes refl) = yes refl
pair (yes _) (no ne) = no (λ { refl → ne refl })
pair (no ne) _ = no (λ { refl → ne refl })
```

`do` notation needs `_>>=_` to be a function. Agda also accepts a
constructor named `_>>=_`, overloaded by the expected type, which would
have let setup, actions and tasks be three data types. `ui.core` uses one
free monad with a `_>>=_` function instead.

```agda
module bind_as_operator where

data M (A : Set) : Set₁ where
  ret : A → M A
  _>>=_ : ∀ {B : Set} → M B → (B → M A) → M A

-- Ag2O: unsupported: non-function operator in do notation.
twice : ∀ {A : Set} → A → M A
twice x = do
  y ← ret x
  ret y
```

Instance search in Ag2O fails in one case where Agda prunes the candidates
by unifying with the argument's type. In `ui.agdax`, `⟨ p ∣ [] ⟩ … ⟨/ p ⟩`
leaves the type of the empty attribute list for the instance to decide;
Ag2O reports both `one-field` and `field-list` as candidates and gives up.
A standalone reproduction with the same shape is accepted, so the trigger
is not yet isolated. agdax offers `⟨ p ⟩ … ⟨/ p ⟩` for an element without
attributes instead.

## Open questions

* Dynamic dependency tracking, where a computed node's dependency list
  changes between runs, is in `signals.dynamic`
  ([decision 1364](1364_dynamic_signal_dependencies.md)). Lazy computed
  nodes are in `signals.lazy`, whose read refreshes only the stale
  ancestors of the node read
  ([decision 1365](1365_lazy_reads_pull_ancestors.md)).
* Keyed list reconciliation (Solid's `For`). The first model replaces a
  list's children when the list signal changes.
* Transitions: showing the previous content while a new resource value is
  pending needs a computed node that reads its own previous value, which
  `eval` does not define. `ui.generation` keeps the committed tree during
  a refetch at the boundary level; a node-level history specification is
  still open.
* `Faults` is an error row. `ui.ssr` has named failures, a failed state and
  a stream in which `catch` shows its fallback
  ([decision 1366](1366_failed_state_in_ssr.md)), and tasks carry erased
  error rows ([decision 1369](1369_typed_error_rows.md)).
* `ui.core` components and the `ui.view` update plans are separate models.
  [Decision 1363](1363_compiled_ui_views.md) compiles a view over a store
  of cells to a signal graph and a template and proves that its output
  agrees with `ui.ssr` after every action. Compiling a component's own
  setup is still open.
* Ag2O does not resolve `depend:` yet; the checks pass `--include` for each
  dependency, as [decision 1328](1328_agda_libraries.md) records.
