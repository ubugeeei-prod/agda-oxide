# Separate the Wasm emitter by responsibility

[Wasm_emit](../../agda-oxide/wasm/wasm_emit.ml) owns the public entry
points, export selection and the order in which imports, functions,
trampolines and cache globals get their indices. Its public interface
and the library's dependencies stay unchanged. Dune keeps the other
modules private.

- `Builder` owns the binary primitives, instruction encoders, type
  indices, module and function state, and value representation.
- `Control` closes the conditionals and loops that the runtime helpers open.
- `Strings` implements the two UTF-16 backends and their shared buffer.
  `Characters` builds the Unicode tables. `Formatting` emits display
  routines and conversions between strings and character lists.
- `Limbs` implements large natural arithmetic. `Conversion` handles
  floating-point and decimal conversion. `Naturals` selects between
  small, machine and multi-limb operations.
- `Foreign` translates host bindings. `Operands` supplies the lowering
  context, literals and inline arithmetic. `Lower` keeps expression,
  statement and fused string-fold emission mutually recursive. A fold
  can request a loop that emits more statements.
- `Readers` exports the host inspection functions. `Assembly` scans the
  lifted definitions and writes the final sections.

Lowering never read the table of constant globals in its context. The
emitter already carries each constant's global and function in the
ordered initializer list. Dropping the extra table preserves cache
initialization order and offsets the allocation increase seen in the
[first split](../bench/history/2026_12_15_wasm_emit/README.md).

The 16 Wasm tests, seven JavaScript backend tests, emission benchmark
test and all 137 conformance snapshots passed. The new cases exercise
each private module through the public interface. All 14 Agda files in
the emitter and benchmark directories passed pinned Agda 2.8.0 and all
four Ag2O evaluator modes. The proofs cover model properties and
individual examples. The runtime tests compare executable behavior.

The snapshot corpus covers 204 agreeing values in 132 accepted modules,
zero traps and five expected check failures. Both string representations
ran under Node. Comparing the original emitter and the split against
`db5a2373d` gave identical SHA-256 hashes for all 17 files built by
`@web/generated`, including the Wasm demo and its host code. The
[probe](../bench/history/2026_12_15_wasm_emit/emit_probe.ml) also
compared the complete in-memory output for eight emission jobs.
