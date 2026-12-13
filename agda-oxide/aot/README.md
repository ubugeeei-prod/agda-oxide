# Ahead-of-time compilation

`ag2o build object` emits a host object exporting `agx_entry`, a zero-argument
function that returns an I64. `ag2o build -o OUTPUT` links that object with the
CLI's C wrapper. `ag2o dump clif` prints the verified Cranelift functions.

[Scalar](../semantics/scalar/scalar.mli) shares builtin and layout checks
with the [JIT](../jit/README.md). AOT emits I64 arithmetic, forward branches,
merge blocks and direct calls within 8,192 builder words per CLI entry.

## First-order natural functions

A closed `Nat` entry can call earlier definitions with one to 64 explicit
runtime `Nat` arguments. For example, `ag2o build -o sum sum.agda` compiles
this program and the linked executable prints `45`.

```agda
module sum where
import Agda.Builtin.Nat as N

triangle : N.Nat → N.Nat → N.Nat
triangle N.zero acc = acc
triangle (N.suc n) acc = triangle n (N._+_ acc (N.suc n))

main : N.Nat
main = triangle 8 9
```

Running `ag2o run sum.agda` returns the same `45` without linking a file.

The [shared scalar traversal](../semantics/scalar/scalar.ml) checks both arms
of each exhaustive zero/successor split for `ag2o run` and AOT.
The [AOT lowering](lower_entry.ml) gives each call a private function specialized
to its known inputs. Self calls must decrease the argument tuple in
lexicographic order or strictly decrease one fixed argument throughout
each call chain. For example, `fib b (a + b) n` can replace
`fib a b (suc n)` even though the accumulators grow.
Admission and specialization each permit 256 visits.
Every emitted natural intermediate must fit in the host's nonnegative OCaml
`int` range. The exported entry still takes no arguments.

[Lowering model](lower.agda) · [Natural witnesses](lower_nat.agda)

The lowering passes build functions through the shared `agx-cranelift` library.
`Clif_dump.render` accepts a checked Agda entry and applies the caller's output
budget to the verified dump. [Cranelift builder and object emitter](../../lib/cranelift/README.md)

The tests link and execute emitted objects. The differential suite groups
functions in host objects and compares each machine result with the portable
evaluator and its checked Agda witness. The evaluator and object compiler
share the traversal for natural calls. Apple AArch64 and System V CLIF
snapshots also cover branch arguments, direct calls and nested selectors.
