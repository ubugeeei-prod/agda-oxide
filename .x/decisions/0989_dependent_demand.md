# Trace which parts of a dependent operand must be built

Start at the operation that needs a value. Follow it to the work that
constructed the value, including any later retry. The
[controls](../bench/history/2026_12_13_dependent_demand/README.md)
show that one occurrence of `snd weq` can be cheap or expensive at the
same type. The two forward and backward uses have different costs.
Equal costs alone cannot identify a repeated reduction. This decision
selects the next measurements. It changes no evaluation rule.

## 1. Find the first consumer in Woset

Keep checking the operand and retain its syntax. The
[existing test](0948_solved_family_demand.md) already skips some
evaluations after checking solves the result family. For a positive
answer at [apply_with_instances](../../agda-oxide/semantics/elab/expressions/expression_arguments.ml#L325),
distinguish checking the operand, evaluating its value, instantiating
the codomain and comparing the result. Include subsequent uses of the
original syntax in evaluation. Follow the actual application and
projection paths, including fused calls, solved metas and retries.

In a separate observer assign bounded event ids to one request and its
children. Record origin, enclosing declaration, binder level, phase
and trial outcome. Attribute steps exclusively to the innermost phase.
Sample allocation deltas around the large calls in a separate run.
Count newly built value and syntax nodes separately from visits and
table hits. Track the first use and the strongest later use through
the end of the scope. Distinguish a head inspection, selection of a
field or endpoint, application, comparison and readback. A bound scan
is work required by the representation. An escaped value, a dropped
event or a truncated run has unknown future demand.

Start with the rigid and path variants in the controls. Determine
whether the backward function triggers two independent evaluations,
a retry, or more work underneath one evaluation. Then check whether
the same origin and call chain occur at Simulation lines 327–328.
If one checked operand is evaluated twice in the same stable scope,
test passing the first result directly to the second use. If only a
projection is needed, test propagating that projection to the producer.
If both uses need different dependent types, retain the ordinary path.

## 2. Separate proof of independence from construction

In [project_transport](../../agda-oxide/semantics/core/eval/eval_fields.ml#L381),
count the parent check separately from `move`. A second projection may
quote the universe and domain only to ask `free_in 0` about the fresh
parent. On success `move` may quote them again at a different level.
Measure both calls, the syntax traversal and the neutral exits. Do not
assume that this branch accounts for the Woset cost.

If the first check dominates, compare a direct occurrence query against
`free_in 0 (quote st (size + 2) v)` for both values. It must account
for elimination spines, binder shifts, tactics, current solutions and
levels. An unknown result requires the original check. An occurrence
keeps the dependent projection stuck. Never reuse syntax at the other
binder level without a justified change of scope.

## 3. Trace the lifetime of a projected line in AbGroup

Separate the finished prefix through 216 from the additions through
220 and 223. At each `move`, follow the level line and domain line
individually into `transport`, `open_record_line` and `transport_line`.
Count lines returned inside a neutral or blocked spine, used at the
opening point, applied at another point, or actually read back later.
Include work caused by searching for a fresh variable and the size of
the environment that would remain live if syntax were delayed.

If a line is opened only at the original fresh point, test carrying
that value directly through the local reduction. If the decision needs
only a head, test deferring the other construction until selected.
Force the ordinary representation before escape or on an unsupported
use. Check the full cost of recovery. Re-entering a suspended transport
or retaining a larger environment can outweigh the saving.

## 4. Test the same question under faces

Use the difference between Cubes lines 229 and 235. Trace which path
point first becomes decisive on each of the eight maps, and which
arguments the evaluator has already built at that point. Compare the
cost of one shared unrestricted read with all restricted reads, proof
applications, comparisons and fallbacks. The [constant closure trial](0985_face_collisions.md)
saved only 140 additional steps. Keep the shared path unless a deeper
choice demonstrably avoids work across all maps. Preserve left priority
on overlaps and the complete spine when a point stays neutral.

## Evidence required before changing semantics-sensitive code

The Dependent JIT Language Specification v0.1 §§4.3–4.4, 6.4, 9.4,
14.5–14.7 and 22 motivate distinct observations, guards and controls.
Keep type obligations, wake conditions and assumptions for reuse
separate. A trace suggests an optimization. It never establishes
independence or conversion. Preserve scope, visibility, relevance,
rewrite and capture behavior, solving, rollback and blocked outcomes.
Test genuinely dependent second fields and levels, delayed solutions,
failed trials and overlapping faces against the reference evaluator.

Bound event storage and count lost events. Keep no graph alive for
measurement. Compare unobserved builds at equal completed declarations
with setup, fallback, CPU, allocation and peak RSS. Check small controls
and the broader successful inventory as well. Record the last completed
declaration and active phase on exhaustion. Reaching a different point
at the same step limit cannot establish a speedup.
