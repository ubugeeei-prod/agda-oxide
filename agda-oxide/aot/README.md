# Ahead-of-time compilation

`ag2o build object` emits a host object exporting `agx_entry`, a zero-argument
function that returns an I64. `ag2o build -o OUTPUT` links that object with the
CLI's C wrapper. `ag2o dump clif` prints the verified Cranelift functions.

[Scalar](../semantics/scalar/scalar.mli) shares builtin and layout checks
with the [JIT](../jit/runtime/README.md). AOT emits I64 arithmetic, forward branches,
merge blocks and direct calls within 8,192 builder words per CLI entry.

## Runtime natural inputs

Save this source as `cases.agda`.

```agda
module cases where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
```

```sh
ag2o build --nat -o cases cases.agda
./cases 0,2,7
```

The executable prints 7, 1 and 36 on separate lines. Each invocation
accepts one comma-separated list of 1 to 4,096 decimal naturals in at
most 81,920 bytes. Invalid input exits with status 2. Overflow exits
with status 1. Exceeding 4,096 recursive steps on any input exits with
status 3. All three errors leave standard output empty.

`ag2o build object --nat cases.agda > cases.o` emits a host object with
the C signature `int64_t agx_entry_nat(int64_t n)`. The accepted range
is 0 through 2⁶² − 1. An invalid argument or overflow in a selected
intermediate returns −1. A `Nat → Bool` main returns 1 for `true` and
0 for `false`, and its linked executable prints those literals. A main
that allocates exports `int64_t agx_entry_data(int64_t n, uint8_t *arena)`
instead. The caller passes an 8-byte aligned arena of the size given to
`--arena-bytes`, 1 MiB by default, and −3 reports that it ran out. The [JIT](../jit/runtime/README.md#compiling-a-natural-function-at-runtime)
and unary AOT entry share the same lowering, including nested cases,
[division](../jit/runtime/README.md#division)
and [recurrences using one or both preceding results](../jit/runtime/README.md#two-preceding-answers).
A step from `k + 2` to `k` evaluates just the even or odd chain.
With no other calls, 8,193 succeeds within the budget and 8,194 exceeds it.
Exceeding the per-input recursion limit returns −2. See the
[Fibonacci](../jit/runtime/README.md#runtime-tail-calls),
[factorial](../jit/runtime/README.md#primitive-recursion) and
[power](../jit/runtime/README.md#fixed-parameters) examples. The entry can also
[use a recursive result](../jit/runtime/README.md#using-a-recursive-result) in
further arithmetic or [combine up to eight recursive calls](../jit/runtime/README.md#combining-recursive-calls).
Calls share one budget of 4,096 steps per input. In a
[case split](../jit/runtime/README.md#choosing-a-recursive-call) only the
selected arm can consume steps or report overflow.
A helper may [increase or decrease parameters by constant or runtime steps](../jit/runtime/README.md#advancing-parameters) while the input decreases.
It can also [compute the initial value](../jit/runtime/README.md#computing-a-recursive-initial-value)
of a primitive recursion or [run on each iteration](../jit/runtime/README.md#calling-a-helper-on-each-iteration).
A helper with one base case may [return a small record](../jit/runtime/README.md#small-records)
while the entry keeps its scalar ABI.
Use `ag2o dump clif --nat cases.agda` to inspect the verified unary function.

[Batch measurements](../../.x/bench/history/2026_12_14_unary_object/README.md)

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
`int` range. The closed entry takes no arguments.

[Lowering model](lower.agda) · [Natural witnesses](lower_nat.agda)

The lowering passes build functions through the shared `agx-cranelift` library.
For unary functions link `agx-aot.lower_unary` and pass
`~front_end:Nat_erased.front_end` to [`Lower_unary`](lower_unary.mli).
The previous `Nat_jit.object_file`, `object_code` and `dump` entry points now
live here with the same arguments. Every object and dump checks the input
word before running the plan. The runtime takes its inputs from checked
OCaml integers and does not link this library.
`Clif_dump.render` accepts a checked Agda entry and applies the caller's output
budget to the verified dump. [Cranelift builder and object emitter](../../lib/cranelift/README.md)

The tests link and execute emitted objects. The differential suite groups
functions in host objects and compares each machine result with the portable
evaluator and its checked Agda witness. The evaluator and object compiler
share the traversal for natural calls. Apple AArch64 and System V CLIF
snapshots also cover branch arguments, direct calls and nested selectors.
