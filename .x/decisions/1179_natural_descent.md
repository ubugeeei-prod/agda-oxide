# 1179. Allow a leading accumulator in closed natural calls

The natural traversal introduced in [1159](1159_natural_calls.md) and
[shared with portable execution](1167_portable_natural_calls.md) checked
the declared lexicographic argument order. A checked tail-recursive
`sum acc (suc n) = sum (acc + suc n) n` failed as soon as its accumulator
grew. Fibonacci with two leading accumulators failed for the same reason.

## Decision

Track the measures that have decreased at every self call in the current
chain. Each step intersects its candidate set with the previous set.
Reject an empty intersection. Independent calls to earlier definitions
start with all measures available, and siblings retain their caller's set.

Bit zero represents the original lexicographic order. This includes strict
descent of the first parameter. Bit i for i > 0 represents strict descent
of parameter i, numbered from zero. One word covers all 64 argument slots.
A nonempty final set witnesses a single common measure along the path.
Checking for any smaller argument independently at each step would allow
a cycle between (0, 1) and (1, 0). We do not search arbitrary permutations.

Each scan visits the argument tuple once. The caller already charges one
visit per argument. The [scalar traversal](../../agda-oxide/semantics/scalar/scalar.ml)
retains the two 256-visit limits and AOT retains its 8,192-word bound.
The mask uses the unboxed 64-bit representation already used in
[Bitset](../../lib/bitset/bitset.ml). A compiler probe checked bit 63, and
the pinned compiler checks the successful scan with `[@zero_alloc]`.

## Evidence

- The [source specification](../../agda-oxide/aot/lower_nat.agda) proves that
  moving the triangular sum accumulator to the front preserves the source
  result for every natural input. The Fibonacci witness checks the tenth
  term. Agda 2.8.0 with `--double-check` and all four native checker modes
  accept the specification.
- The [backend tests](../../agda-oxide/aot/lower_test.ml) cover a growing
  and shrinking first argument, a strictly lexicographic chain with no
  fixed decreasing parameter, and independent nested measures. They reject
  both orientations of the alternating cycle, arithmetic overflow and
  exhausted specialization fuel.
- [Linked results, overhead and comparison with a boxed mask](../bench/history/2026_12_14_natural_descent/README.md)
  were measured against 11c9afdb. The executable checks are separate from
  the source proof.
