# Compile `ui.core` views to a signal graph and a template

[Decision 1332](1332_typed_declarative_ui.md) kept `ui.core` components and
the dynamic models (`signals.graph`, `ui.view`) apart, and listed a
compilation between them as an open question. `ui.compile` closes it for
views: a view compiles to a graph and a template, and the compiled output
agrees with `ui.ssr` initially and after every action of any trace.

## Decision

- **References.** The compiler instantiates `ui.core`'s abstract reference
  type `R` with `Ref Γ`: a getter and a setter on a store `Env Γ` of cells.
  `ref x` reads and writes the cell `x`. `view-at vs` turns a view over
  `Ref Γ` into the view over `Id` that `ui.ssr` renders when every
  reference reads the store `vs`.
- **Templates.** A `Template` is the static structure of the view. A hole
  stands wherever the view reads a signal. Each hole holds a decidable value
  computed from the cells: the text of a `show`, the encoded value of an
  attribute, or the condition of a `switch`. `branch` keeps both branches
  compiled and shows one. Lists, keyed lists and nested components are
  regions: their hole holds the whole fragment. A Suspense boundary is
  `boundary`, and `catch` compiles to its content. The first render never
  fails, as in `ui.ssr`.
- **Graph.** The cells are the source signals of a `signals.graph` graph,
  and every hole is a computed node above them. An action runs against the
  cells. The batch writes every cell, and one `propagate` updates the holes.
  `sweep` makes the cache equal to evaluation from scratch and the change
  mask exact.
- **Output.** The template filled from the holes is the DOM. It uses the
  same named render steps as `ui.ssr`, which this change lifts out of
  `where` clauses (`text-node`, `element-node`, `attribute`, `pick`,
  `settle`, `widen-left`, …). The render itself is unchanged.

## Theorems

| Name | Statement |
| --- | --- |
| `compiled v e vs` | `fill (compile v) (fill-env (compile v) e vs) ≡ render (view-at e v)` |
| `start-agrees cs v vs` | `output cs (compile v) (start cs (compile v) vs) ≡ render (view-at vs v)` |
| `trace-agrees cs v h as vs` | `output cs (compile v) (play cs (compile v) h as (start cs (compile v) vs)) ≡ render (view-at (replay h as vs) v)` |
| `act-consistent` | An action keeps `cache st ≡ eval network (src t base (sources cs (written st)))` |
| `act-exact`, `hole-kept` | After an action the change mask is exact, so a hole whose bit is clear keeps its value |

`ui.core_examples` evaluates the compiled counter (its first output is
`first-render counter`, and two increments show 2 and 4) and a keyed todo
list after a write.

## Not claimed

- **Component setup.** The theorems are about views over a given store of
  cells. A component's own setup is not compiled. `R` must be a function
  `Set → Set`, so a reference cannot carry its position `Γ ∋ A`, which lives
  in `Set₁`. Allocating typed cells while setup runs would need that. Agda
  also cannot prove internally that a component run at `Id` and at `Ref Γ`
  builds the same view (parametricity). For a concrete component such as
  the counter, the agreement holds by evaluation.
- **Nested components.** A nested component's cells keep their initial
  values (`fixed`). The model writes only the store's cells.
- **Tasks.** `run` asks the host about a task. An action that awaits a task
  still running stops there. An optimistic layer folds its commit into the
  cell, or shows its update while the task runs. `ui.ssr` has no result of
  an asynchronous signal, so neither does the compiled graph: an `async`
  hole stays waiting.
- **Precision of dependencies.** A hole reads every cell. A write therefore
  recomputes every hole, and the equality check stops the holes whose
  fragment did not change. The DOM then changes only at holes whose bit is
  set. Precise dependencies need references with positions, or dynamic
  dependency tracking.
- **Handlers and patches.** Handlers are not dispatched from the DOM; any
  `Action (Ref Γ) ⊤`, such as a handler's body, may form a trace. The
  output is the template filled from the cache. A structural DOM patch
  like `ui.view.plan` for templates is not modelled.
- **`ui.view`.** It is not the target. Its `each` requires fixed items under
  one wrapping element, and it has no availability or boundaries, so not
  every `ui.core` view fits it.

## Evidence

Pinned Agda 2.8.0 and Ag2O in all four evaluation modes check `ui.ssr`,
`ui.compile` and `ui.core_examples`.
