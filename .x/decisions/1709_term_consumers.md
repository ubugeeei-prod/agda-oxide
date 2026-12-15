# Use Term directly in erasure, proof search and backend tests

All 253 kernel references in these four directories use declarations that
`Term` owns. Erasure consumes checked terms, binder metadata and primitive
tags. In particular, `Term.Print` is the character property used for
`isPrint`. Proof search builds terms and the JavaScript and Wasm tests
read back constructor values. Both emitters still consume erased programs.

Use `agx-semantics.term` in the two libraries and the three tests that
refer to it directly. This makes the proof search test's dependency
explicit. The `Erase.closed_value` signature names `Term.term` directly.
The compatibility module includes that same type, so callers using
`Core.term` need no conversion. The eight changed OCaml sources and
interfaces report `Term` as their only direct kernel module in `ocamldep`.

On `51eda6bee`, pinned OxCaml 5.4.0+ox with Dune's `wasm` profile
produced identical arm64 object files before and after the change for
`Erase`, its three private modules, `Prove`, `Js_emit` and `Wasm_emit`.
The [emission probe](../bench/history/2026_12_15_wasm_emit/README.md)
produced eight byte-identical outputs for typed formatting, JSON parsing,
the JavaScript interpreter and the SMT solver across both string modes.
Two measured rounds allocated 43,580,144 bytes in each build. The probe
times emission after erasure. The object comparison covers the changed
production code directly.

The four component test suites passed 58 named cases, and the separate
JavaScript and Wasm conformance run matched all 139 existing snapshots.
