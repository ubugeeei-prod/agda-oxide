# 2267. Share completed calls within one lossy reduction

In Cubical GroupPath, projecting different fields of a record repeats
nested function calls with identical arguments. [2264](2264_solved_spines.md)
already shares the initial application during conversion fallback.
The repeated calls here occur inside a single reduction.

Let the outer nonempty function application own a temporary table.
Use it only for lossy inference outside line reading, operand capture
and rewriting. A reduction sees fixed definitions and solutions.
Save only completed nested applications costing at least 512 steps.
Keep eight recent entries in each of 16 buckets selected by callee.
Release the entire table at normal and exceptional exit.

Require the same callee and exact arguments. A shared subtree needs
no traversal. Otherwise compare at most 96 nodes, charging the walk
and declining unrecognised shapes. Compare retained call results as
well as their syntax. Keep the caller's original arguments for the
outer call wrapper. Use the conservative depth calculation from
[2260](2260_inspection_depth.md) for deeper hits and propagate the
bound to enclosing reductions.

The [Agda model](../../agda-oxide/semantics/core/eval/eval_sealed.agda)
proves lookup agrees with a fixed evaluator given completed results
and exact equality witnesses. The native tests separately exercise
sharing, argument differences, collisions, traversal exhaustion,
depth propagation and cleanup after budget exhaustion. The existing
Relay example took 9,199 steps before and takes 3,095 in all four
modes now. Check the exact new boundary and retain its three negative
controls.

[Measured costs](../bench/history/2026_12_16_nested_calls/README.md)
include increased peak memory on the full GroupPath. Can we avoid
recomputing expensive solved projections across consecutive checks
without retaining the graph after a solution changes?
