# Keep backend module names local to their consumers

Use `Names` and `Runtime` inside the JavaScript emitter and `Terms` inside
erasure. Tests comparing both targets use `JsEmit` and `WasmEmit`. Keep
single-use test registrations under their original names so each test
runner lists the actual suites. File names and installed interfaces stay
unchanged.

Patterns such as `Term.Pi` already determine the binder type. For records
without that context, annotate the operand or record once so field access
uses the same names as the definition.

On `666622c2a`, pinned OxCaml 5.4.0+ox with Dune's `wasm` profile produced
identical arm64 instruction bytes (`otool -t`) for the six changed
production units. The symbolic disassembly differed only in source spans
embedded in generated labels. The counter demo's JavaScript and
declarations matched byte for byte, as did all eight outputs of the
[emission probe](../bench/history/2026_12_15_wasm_emit/README.md).
Two rounds allocated 43,580,144 bytes in each build. All 58 component
cases and 139 JavaScript and Wasm conformance snapshots passed.
