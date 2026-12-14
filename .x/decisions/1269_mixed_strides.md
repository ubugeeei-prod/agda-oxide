# Reconstruct a whole recursive argument list

[Decision 1266](1266_constant_strides.md) bounded each changing parameter.
The shared [JIT and AOT lowering](../../agda-oxide/jit/nat_jit.ml)
also admits bodies that combine several such arguments. A scalar theorem
alone does not show that the body sees the right values in the right order.

In the [Agda model](../../agda-oxide/jit/nat_jit.agda), pair each value
with its stride in `Slots`. Zero represents a fixed parameter. The
inductive structure keeps values and strides aligned. The source takes
one step on every slot before each recursive call. The implementation
model computes the terminal list once, then reconstructs the argument
list from the number of steps still to unwind.

`same-end` proves that taking one source step leaves the terminal list
unchanged at the new depth. `restore` recovers every slot together.
`Mixed.reversal` uses both facts to prove agreement for an arbitrary
seed and a body that reads the full list and the recursive answer.
`Mixed.preserves` lifts it to the metered evaluator. With insufficient
fuel, `Mixed.short` finds the exact suffix of source calls that ran,
including the attempted step that can report overflow. The cost lemmas
account for all paid steps on success and exhaustion.

This starts after the individual terminal range checks and assumes a
seed and body without nested calls. Relating checked syntax, machine
registers and the native calling convention to the model remains open.

Agda 2.8.0 with `--safe --without-K --no-libraries --double-check`
and Ag2O in reference, cached, projection and native modes checked
467 definitions. Each rejected five separate mutations to the model.

| Mutation | Failing equality |
| --- | --- |
| Keep the old value in `next-call` | `same-end` |
| Add the depth instead of the product in `terminal` | `same-end` |
| Rewind by k instead of k + 1 | `Mixed.unwind` |
| Skip one extra outer call on exhaustion | `Mixed.short` |
| Swap the two moving outputs around a fixed slot | `mixed-return` |

The [execution checks](../bench/history/2026_12_14_strides/README.md#end-to-end-checks)
exercise a 35-argument function with strides three and six in both backends.
