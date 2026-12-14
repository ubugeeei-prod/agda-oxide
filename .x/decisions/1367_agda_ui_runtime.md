# A UI runtime written in Agda, for Wasm

The owner wants the UI framework to target Wasm, with JavaScript only as
DOM glue. `apps/website/agda_demo/ui_runtime.ts` interprets `ui.core`
views in TypeScript: cells, bindings, the `Prog` free monad and the DOM.
With foreign bindings in the Wasm backend
([decision 1366](1366_wasm_foreign_imports.md)), the interpreter itself can
be Agda, compiled with the component, so that the signal graph,
reconciliation and handlers run in Wasm and only DOM calls leave it.

## The library

`ag2o-ffi_ui` is a foreign library ([decision 1328](1328_agda_libraries.md#foreign-libraries-amended))
that depends on `ag2o-ffi_js`, `ag2o-ui`, `ag2o-prelude` and
`ag2o-signals`. Its flags are `--without-K --erasure`, because `ui.core`
turns on `--erasure`. `ffi_ui.run Backend` exports `start id component`,
which sets the component up, mounts its view into the element with that
id, and returns. It uses `ffi_js.dom`, a new `ffi_js.ref` of mutable
references (`new`, `get`, `put`; in Wasm a one-element array, never a host
call), and four postulates of its own: the input value and key of an
event, the live `value` property, and `unsupported`, which throws on a
construct the runtime does not run yet.

The JavaScript build runs the same module, so the JavaScript and Wasm
builds of a page are the same program on two backends.

## Semantics

| `ui.core` | Runtime |
| --- | --- |
| `new-cell` in setup | a `Cell`: a reference to the value and one to the bindings that read it |
| `observe`, `constant`, `map`, `combine` | read now, subscribing the reading binding to each cell |
| `write`, `update` | set the value, clear the cell's readers and rerun them; each rerun reads and subscribes again |
| `sample-now` | read without subscribing |
| `text`, `show`, `element`, `void` | DOM nodes; `show` and each `attr` are bindings; `value` sets the live property, other attributes go through `ui.html.encode` |
| `on e h` | a listener per element; the payload is read by the event constructor (`tt`, the input's value, or the `Key`) |
| `nested`, `island` | the component's setup, then its view |
| `suspense`, `catch` | the content, since nothing waits or fails yet |
| `for eq key s item` | keyed reconciliation, below |

Every binding belongs to a region with a liveness flag. A removed list
item clears its flag, so its bindings stop rerunning and are not
resubscribed.

### Keyed `for`

The rows of a `for` are kept in a reference: key, node number, DOM node and
region. On a new list, `ui.keyed.reconcile` assigns each key its old node
number or a fresh one. A key with an old number keeps its row and node; a
fresh one mounts `item x` in a new region. Rows whose numbers are gone are
removed from the DOM and their regions cleared. Then every row's node is
appended in the new order; appending a node that is already a child moves
it. `ui.keyed.keeps-nodes` proves the reconciliation keeps a kept key's
number, and the runtime maps numbers to nodes one to one, so a kept key
keeps its DOM node. The rows live in a `<span style="display: contents">`.

## Evidence

- Pinned Agda 2.8.0 and Ag2O check `ffi_ui.run`.
- `js_emit_test` compiles a keyed todo list with this runtime to
  JavaScript and to Wasm, runs both on a DOM model under Node, and requires
  the same HTML after each click (add, reverse, remove first) and the same
  `<li>` node for every kept key.
- `apps/agda_demo` mounts the markup counter and the todo list from both
  builds. The browser tests click through each pair, compare the DOM after
  every event, and check that the kept items are the nodes they were
  before an insert, a reverse and a removal.
- [Measurements](../bench/history/2026_12_14_wasm_ui_runtime/README.md):
  the Wasm module is 78.6 KB (19.1 KB gzip) against 81.7 KB (16.1 KB) of
  JavaScript; a counter click takes 9.2 µs against 6.3 µs; keyed updates
  are about 20% faster in Wasm and superlinear in both, from the quadratic
  key lookup with character-list comparison.

## Order of the remaining work

1. A map from keys to rows, and small naturals in both backends.
2. Asynchronous signals, tasks (`fetch`, `delay`) and the Suspense and
   error boundaries, through host callbacks, for the Search page.
3. `switch` and `each`, and batching of reruns per action as the
   TypeScript runtime does.
4. Delegated listeners, and `ui_runtime.ts` reduced to the host module
   once the Search page runs on this runtime.
