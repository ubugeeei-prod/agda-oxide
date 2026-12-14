# Agda in the browser

This page runs a counter written in Agda. [`counter.agda`](counter.agda) is a
`--safe` module in the Elm architecture: `init`, `update` and `view` are
ordinary Agda definitions, and the module proves properties of `update` beside
them. `ag2o build --target js` compiles it to the ES module and TypeScript
declarations in [`generated/`](generated). [`host.ts`](host.ts) is the only
code that touches the DOM: it renders the `Html` value that `view` returns,
turns clicks into `Message` values and calls `update`.

```sh
ag2o build --target js --export init --export update --export view \
  -o generated/counter.mjs counter.agda
```

The second counter is signal-based. [`signal_counter.agda`](signal_counter.agda)
drives the `ui.examples` counter of [`ag2o-ui`](../../lib/agda/ui/README.md):
the page renders the mounted DOM once, and each click asks Agda for the next
screen and the DOM patch of that batch's sweep, which
[`signal_host.ts`](signal_host.ts) applies to the live nodes. The module
checks by evaluation that the patch turns the shown DOM into the next one,
and reuses the library's theorem that the patched DOM is the view rendered
afresh. The host attaches the one click handler itself; generated event
delegation belongs to the UI IR of decision 1342.

The third counter is written in markup. [`html_counter.agda`](html_counter.agda)
uses `html⟦ … ⟧` (`--html-syntax`, decision 1352) over lane B's `ui.core`, and
[`ui_runtime.ts`](ui_runtime.ts) runs it: it sets the component up, mounts the
view once, binds each signal to its text node or attribute, and delegates each
event to the handler the view declares, passing the payload (nothing for a
click, the input's value, the key). An action runs as one batch, after which
only the bindings that read a changed cell rerun. [`html_host.ts`](html_host.ts)
attaches no handler of its own.

The search box ([`search.agda`](search.agda), lane B's markup fixture) adds
asynchronous signals: `debounce` and `async` run their tasks when the query
changes, only the latest generation commits, a pending value shows the
Suspense fallback, and a failed one the error boundary's. Tasks reach the
network only through the host's `fetchText`; [`search_host.ts`](search_host.ts)
answers from a word list and fails for a query with `!`.

The last section runs the markup counter and a keyed todo list
([`keyed_todos.agda`](keyed_todos.agda)) on the UI runtime written in Agda,
[`ffi_ui.run`](../../lib/agda/ffi_ui/README.md). [`wasm_demos.agda`](wasm_demos.agda)
is compiled twice: with `--target wasm`, where cells, bindings, actions and
keyed reconciliation run inside the module and only DOM calls reach
JavaScript, and with `--target js`, as the differential.
[`wasm_host.ts`](wasm_host.ts) mounts both, and the browser tests require the
same DOM after every click and the same `<li>` nodes for kept keys after an
insert, a reverse and a removal ([measurements](../../.x/bench/history/2026_12_14_wasm_ui_runtime/README.md)).

```sh
ag2o build --target wasm --include … --export counter-at --export todos-at \
  -o generated/wasm_demos.wasm wasm_demos.agda
```

The generated files are committed so the site build needs only Vite.
`dune build @apps/agda_demo/runtest` rebuilds them and fails when the
committed copy is stale.
[Backend record](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md) ·
[Foreign interface record](../../.x/decisions/1342_javascript_foreign_interface.md)
