# Keep path handlers folded through full solution readback

[Completed member scans and line captures](2367_woset_components.md)
moved Woset Simulation into `F/IsSupremum`. The next three issues involve
type inspection, constructing a solution and comparing two partial
elements. Each decision uses the current input, checked definitions
and solver state available on the first encounter. Keep them in shared
evaluation and unification. They introduce no execution history, EvalJIT
artifact, RuntimeJIT work or target-specific rule. This follows the
owner's *Dependent JIT Language Specification v0.1*, sections 9.4, 14.7
and 22.

## Use the upstream endpoint fix

Two formerly successful controls failed in Join.Properties. A stuck field
helper took two literal interval endpoints among twelve arguments.
The [path endpoint rule](2369_interval_clause_endpoints.md) walked
through the final ordinary Pi binder to look for a path coordinate.
Computing the result type led back to the same field. The depth limit
was reached with 99,911,508 steps still available in that module.

An independent trial stopped at the last literal endpoint if its type
was a Pi. It restored both controls. Concurrently, [decision 2378](2378_ordinary_interval_arguments.md)
solved the same problem by checking the syntactic Pi prefix before
instantiating any binder. Keep that upstream implementation and its
tests. The local alternative survives only as a benchmark patch.

## Two handlers under a dependent sum

The full-context readback of a dependent sum opened a relation under
a binder. Inside a rigidly blocked call to a binary quotient recursor,
two final arguments each took three points and a path. Instantiating
one during quotation exposed a proof through `ΣPathP`, `toPathP` and
transport. The [projected handler rule](2361_projected_handlers.md)
already knows how to close such a function. That rule was confined to
the renamer under a projection. This inner call has no outer projection
on its own spine.

Share the syntax copier and eligibility checks between renaming and
readback. For this additional case require a full solution, a rigid
blocker and two actual lambda operands with the four binders and
application body. The caller already has the identity substitution.
Read the rest of the spine first. Try each handler independently.
These operand patterns never demand a pending call. A miss goes through
ordinary quotation of the original value with the target and level
checks intact. Ordinary readback, flexible blockers, non-unique inference,
operand capture and rewriting keep their previous behavior.

The target must be born at or after the completed meta boundary.
The copier checks each surviving definition against the corresponding
global boundary, rebases only supported images, and inspects solved
lambdas in their own empty environment. It never retains a meta in the
copy. Preserve the limits of 768 charged visits per handler, depth 64,
32 addressable slots and two levels of constructor images. A failed
attempt pays for its visits. Exhaustion propagates. Keeping syntax can
move work to a later consumer.

## Choose a branch from the current value

After the assignment, three comparisons under different binder depths
repeatedly quoted a captured partial union. In each comparison, one
solution had invalidated the opening table. [Projected face selection](1248_projected_faces.md)
was also disabled by that test, even though the selector reads the
current arguments and singleton assignment directly.

Keep the active conversion scope and the guards on reading a line,
operand capture, rewriting and unique inference. For a projected union
use the ordinary long-conversion threshold
while the opening is current. After a solve, test the canonical
projection from a visible registered union 2,048 steps before the
capture threshold. Check its interval kit, determine the branch
from the left face and current map, then quote and evaluate the selected
projection with canonical evidence in the face environment. It can
still depend on the assigned coordinate. No old opening is consulted or
made eligible again. Keep the long-conversion threshold for general
restrictions and the separate rule for fields embedded in syntax.

Immediate selection in every comparison raised median peak RSS in a
polynomial control from 1.120 to 1.349 GB. The assignment probe
showed slightly less allocation, so those bytes alone do not explain
the change. Keep ordinary readback during the first half of the
4,096-step warmup. The shorter retry delay after an unsuccessful
capture comparison already qualifies. The threshold is a cost choice
and cannot make an old observation usable. Median peak RSS returned
to 1.116 GB while all three measured Glue comparisons still benefit.

[Handler.reopen](../../agda-oxide/semantics/core/rename/rename.agda)
models lookup after rebasing. The [partial-element laws](../../agda-oxide/semantics/core/eval/eval.agda)
cover branch selection with evidence. Neither proves end-to-end
refinement. Native tests exercise levels under binders, mixed success and
fallback, target occurrences in the prefix and handler, and selection
after a solve with the previous opening still disabled. Tests cover
the step before admission and the first eligible step.

[Measurements and trials](../bench/history/2026_12_17_woset_handlers/README.md)
include the allocation cost of advancing beyond the old limit and the
individual reads that became more expensive. Simulation still exhausts
the budget. All 31 late stack samples include a free-level walk
under lambda comparison. Giving each open body its own table moved a
later quotation forward by more than 116 million steps but increased
allocation and never finished the assignment. Can a transported field
carry enough information to avoid the next bound traversal without
retaining its whole environment?
