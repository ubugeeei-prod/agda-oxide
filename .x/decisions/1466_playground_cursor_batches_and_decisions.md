# Add three small proof-driven playground examples

The examples pair an operation with a property users can inspect and change in
the playground. The list zipper reconnects a local cursor step to the full
list. The prefix sum proves that splitting the input into batches leaves the
results unchanged after carrying the running total. The formula decision
procedure returns a witness or a refutation indexed by the same formula.

The examples import only builtins and include concrete results proved by
reduction. Each uses the playground's one-million-step budget in the native
Dune checks. The catalog tests cover index generation and the browser suite
checks every curated example through the Wasm worker.

The examples also expose closed natural and Boolean results. The backend
snapshots check five values against the evaluator in both JavaScript and Wasm.
