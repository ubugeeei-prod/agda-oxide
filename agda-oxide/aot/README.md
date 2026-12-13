# Ahead-of-time compilation

`ag2o build object` emits a host object exporting `agx_entry`, a zero-argument
function that returns an I64. `ag2o build -o OUTPUT` links that object with the
CLI's C wrapper. `ag2o dump clif` prints the verified Cranelift function.
The [JIT](../jit/README.md) consumes the same checked entries.

[Scalar](../semantics/scalar/scalar.mli) checks builtin identity, constructor
layouts, case trees, references, visit limits and every natural intermediate.
The AOT emitter turns accepted operations into I64 instructions, forward
branches and merge blocks. It bounds each CLI entry to 8,192 builder words.
[Lowering model](lower.agda) · [Admission and bounds](../semantics/scalar/scalar.ml)

The lowering passes build functions through the shared `agx-cranelift` library.
`Clif_dump.render` accepts a checked Agda entry and applies the caller's output
budget to the verified dump. [Cranelift builder and object emitter](../../lib/cranelift/README.md)

The tests link and execute emitted objects. The differential suite groups
functions in host objects and compares each machine result with the independent
JIT and its checked Agda witness. Apple AArch64 and System V CLIF snapshots
also cover branch arguments, direct calls and nested selectors.
