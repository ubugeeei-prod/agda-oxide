# Reuse subtree bounds during one operand evaluation

A comparison cannot share most [Woset openings](0981_cubical_expansion.md).
Give application and projection evaluation in Context.eval the same
scope as a conversion when paths are available. A scope never spans
separate operand evaluations. Only the entry solution state is eligible.
The evaluator does not install globals. Leave reference and projection
modes, rewriting, captures and full uniformity scans on the ordinary
path. Nested work borrows the outer scope. Drop all references on exit
including exceptions. Forked states start empty.

After 256 visits in a live traversal, remember the exact contribution
of each completed value. Start a subtree at zero and combine its maximum
with the previous bound. Saving the accumulated maximum would import
unrelated earlier siblings into future calls. Use the original 256-way
direct map, compare by identity and check depth and steps even on a hit.
Later traversals can use the table immediately.

[TransportScope](../../agda-oxide/semantics/core/eval/eval.agda) shows freshness
under the premise that the saved bound is exact. The
[tests](../../agda-oxide/semantics/core/unify/unify_test.ml) exercise different
preceding siblings, solves, rollback, fork, eviction and exceptions.
[Measurements](../bench/history/2026_12_13_cubical_sharing/README.md#operand-bounds)
favor immediate lookup after activation. The incomplete upstream Woset
control used more resources to reach the same limit. Avoiding the
repeated evaluation of the dependent projection remains open.
