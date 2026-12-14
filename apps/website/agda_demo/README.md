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

The generated files are committed so the website build needs only Vite.
`dune build @apps/website/agda_demo/runtest` rebuilds them and fails when the
committed copy is stale.
[Backend record](../../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md) ·
[Foreign interface record](../../../.x/decisions/1342_javascript_foreign_interface.md)
