# Share the shifted atom at repeated EvalJIT level successors

Follow *Demand-driven checking and JIT language specification v0.1*
§§14.6–14.7 and [the attribution rule](1014_jit_attribution.md).
Extend the [input guard work](1289_eval_jit_reuse.md) to repeated
resolved `Level_suc` instructions. A live bare rigid is stable within
one guarded straight-line body. The normal evaluator already builds a
shifted atom directly after forcing. The new opportunity is to share
that work across sites whose operands are known at activation.

## Preserve observable identity

[Woset Simulation](../bench/history/2026_12_14_eval_jit_successor/README.md)
has two nonadjacent successors of the same environment slot. With a
bare rigid input `x`, forcing is inert and shifting by one yields
`VLevel (0, [(x, 1)])`. Store the pair `(x, 1)` once at the first use.
Use a nullable binding so the miss path needs no element. On a miss run
each original operation at its own depth. A meta's solution can change
between the two operations. Do not keep the binding across calls.

The [capture matcher](../../agda-oxide/semantics/core/unify.ml)
compares the level by identity and then the list by identity. It
charges a step at each distinct boundary before the already identical
rigid input. It destructures the pair and never tests its identity.
Sharing the complete result or just its singleton list changes which
budgets succeed. Construct both the list and level at each use.
A test of the shared-list counterexample exposed coalescing of
identical wrapper constructions in the pinned compiler. Pass the pair
through `Sys.opaque_identity` at each construction, check the generated
native pair and test the real matcher with budgets zero through four.
Revisit this choice if another consumer starts comparing element
identity or if the compiler changes allocation behavior.

## Keep selection out of evaluation

[The mixed planner](../../agda-oxide/semantics/jit/eval/rigid_level.mli)
counts successor uses in a dense slot array during the maximum scan.
A maximum over the same slot twice and a successor have separate fees
and binding types. Each callback receives the number of uses in one
group. Reject the entire group or emit the binding at its first use.
The enclosing compiler checks solution identities, visibility,
primitive definitions, input layout and available depth.

With `n ≤ 512` operations, `a ≤ 32` inputs and `s ≤ 528` initialized
maximum cells, preparation uses O(n + a + s) work and space outside
callback costs. A rejected group can require one more linear pass.
The generated code has no search. Existing maximum-only clients
use the same group logic on their own representation. Converting
through the mixed representation raised allocation from 37,456 to
58,232 bytes for 512 dense operations. The direct path restores the
previous budget in every measured case.

## Evidence and open questions

The [Agda model](../../agda-oxide/semantics/jit/eval/rigid_level.agda)
checks the two-use observation for the bare-rigid fragment and counts
saved allocations for additional uses. The native tests exercise
selection, misses, identity and the real evaluator. The diagnostic
compiler compares sampled results and resource behavior to ordinary
evaluation. Implementation refinement and CertificateEval remain open.

The priced trial saves 24 bytes per pair and 48,525,880 bytes over
523,636,858 evaluator steps. The short prefix costs more instructions
including compilation. In the two longer pairs the combined counts
fall by 0.041% and 2.343%, with control variation larger than either
difference. The recorded GC counts cannot explain that spread. The
setup price also underestimates the compiler overhead in the short
validation runs. Keep prices, horizons, native loading and trust
selection in the private experiment. Neither the installed checker
nor user-program compilation changes.

A useful next measurement would isolate preparation from execution
using repeated batches in a single loaded checker. Estimate marginal
compilation costs with paired batch sizes. Check the stability of
the input shape outside this prefix before predicting a miss rate.
