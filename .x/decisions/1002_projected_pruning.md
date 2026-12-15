# Skip right-hand side readback when a projection rules out pruning

In the Woset projection control, the neutral argument collector at
Simulation.agda:695 sees a projection before the six applications. Spines
store the outermost elimination first. The collector returns None at
that projection for every possible set of free variables. Computing
those variables by reading the whole right-hand side back can exhaust
the step budget before the first argument is examined.

In [prune](../../agda-oxide/semantics/core/unify/unify.ml) skip this one
unsuccessful narrowing attempt in cached and native modes, with operand
capture and rewriting inactive. Preserve assignment, restrictions,
comparison, postponement and the later retry. Keep ordinary handling of
an application whose argument contains a projection. In particular,
the projected rigid heads considered in [1000](1000_projected_arguments.md)
still participate in the final retry.

The [measurements](../bench/history/2026_12_13_woset_solution/guard.md)
include a completed projected-hole control, the original assignment
limit, a source control reaching the following operand, and a wider
inventory. The rule follows the distinction between observing a
component and discharging the enclosing obligation in the Dependent
JIT Language Specification v0.1 §§4.3–4.4, 6.4 and 9.4.

The ProjectedHole example in unify.agda checks inference and
computation. The native tests exercise the collector indirectly
through trial rollback, waiting under a small depth budget, successful
retry and a conflicting field. Neither establishes a full implementation
refinement. Would detecting projections deeper in the spine pay for an
extra guarded scan? The observed cases need only its first cell.
