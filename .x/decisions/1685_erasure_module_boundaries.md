# Separate the erased IR, admission, and term lowering

The erased IR module owns representations, closure conversion, and the
string-fold view used by backends. The classification module computes
retention and admitted runtime shapes in one bounded context. The term
lowerer turns checked expressions and case trees into that IR.
The public module owns export metadata and the whole-program passes.
Its signature and the backends' entry points are unchanged.

All 19 erasure cases still run in one native executable. The JavaScript,
Wasm, and JIT suites pass, as does the JavaScript conformance inventory.
The applied-signature witnesses preserve their values and artifact bytes.
The 17 generated web artifacts also have the same SHA-256 digests.
Pinned Agda and all four Ag2O evaluator modes accept the split proofs.

The largest file in the split is 614 lines. The
[paired compiler measurements](../bench/history/2026_12_15_erase_modules/README.md)
found no detectable change in JavaScript or WebAssembly emission time.
