# Share bounded identity substitutions and stop at their first live variable

## Decision

The [free-level census](2436_level_visits.md) found many environments
of bare variables in descending order. Observing a prefix gives no
guarantee about the rest. Obtain that guarantee at construction.

Five line builders in the common evaluator use a single immutable
table. Entry n contains the bare levels n − 1 through zero. Add one
cell to the previous entry for each size through 64, using linear
setup space and work. Lookup is constant time. The table owns no
user graph, syntax, solution or session state. Larger requests keep
the previous list construction. Preserve explicit context charges.
Extending a shared list with ordinary operands preserves its tail.
Copying the spine or appending extra arguments can lose that property.

The walker visits live cells in order. The head level of a candidate
suffix selects a table entry. Only physical identity of the nonempty
list with that entry certifies the suffix. This check uses a
non-forcing peek. Visit the first live cell normally, including fuel,
depth, the [component ceiling](2415_component_bounds.md) and any
active table operations. Its exclusive bound covers every later
cell. An inactive leading slot contributes nothing. Keep advancing
the mask until a live slot is found. A full mask stays full under
arithmetic shift. Exact bounds, unselective binders and mask overflow
use the same rule with every slot live.

The work after reaching the first live shared cell is constant.
Finding that cell still costs the preceding prefix, including holes
in a sparse mask. Body analysis, work on other captures and arbitrary
environments remain bounded by the original rules.

## EvalJIT

The [private transport specialization](1942_private_transport_bounds.md)
can see identical operand values in different lists. A copied list can
take more ticks even when every live operand is physically identical.
Record the cutoff index, or absence of a cutoff, alongside the frame's
weak guards. Match the live cell as before and require the same stop
in the root and in any rebuilt leading closure. On a difference, miss
without spending fuel. Keep no list reference. A last selected cell
needs no additional guard when its remaining mask is zero.

Construction and the bound calculation use only the current inputs.
EvalJIT guards an observed cost. RuntimeJIT has no role in this change.
This follows the owner's *Dependent JIT Language Specification v0.1*,
sections 9.4, 14.7 and 22.4.

## Evidence and open question

The [matched checks and fixed budget](../bench/history/2026_12_18_identity_environments/README.md)
show 200,800,993 fewer steps at the same Woset image. More images fit
in the same budget, with higher cumulative allocation at that later
point. Peak RSS increased in the initial matched pair. Three completed
controls have small instruction increases. Woset remains incomplete.

[TransportScope](../../agda-oxide/semantics/core/eval/eval_limits.agda)
proves the bound and ceiling facts for descending levels under a
Boolean mask. It assumes the representation and does not verify
native identity, the mask analysis or resource accounting.
[Evaluator tests](../../agda-oxide/semantics/core/eval/eval_limits_test.ml)
exercise those boundaries. [Replay tests](../../agda-oxide/jit/eval/transport_bound_test.ml)
distinguish copies in both directions, including an inner closure.

The function transport builder still copies an outer list when
appending arguments. Can it avoid those copies while preserving
the de Bruijn indices of the quoted body and its extra arguments?
