# Check the natural numbers with infinity examples

The [survey](../bench/history/2026_12_23_bottlenecks/remaining.tsv) timed out
on `Graded.Modality.Instances.Nat-plus-infinity.Examples`. Replay this
root separately. Keep the original include roots, source bytes and
checker budgets. Reduce the OCaml heap space overhead setting to 12
and allow enough wall time for each process to finish. All four
reported the same 1,406 definitions.

Count only this path. The other replays of Fundamental.Nat,
Fundamental.Unit and Heap.Typed.Reduction still stop at implicit
arguments. Which of their pending equations can be solved in scope?

See the [measurements](../bench/history/2026_12_24_graded_infinity_examples/README.md).
