# Keep short free-level walks local and share the middle of longer walks

## Decision

[Sharing within a line](2435_line_components.md) left a question about
the first 256 visits. In the late Woset window 95.2% of visits still
precede a table. 82.2% of those prefix visits see a rigid variable
with an empty spine. Such a variable is already forced and contributes
just its level plus one. Charge one tick and enter the current depth,
including the depth block update. Use the same contribution for the
exact maximum, live maximum and [component ceiling](2415_component_bounds.md).
Read operand cells through the ordinary observation boundary. Once a
walk uses a table, keep the regular lookup and replacement order.

Keep the three cursors and the mutually recursive list loops local
to the walk. The list loops inspect cells, spines and level atoms in
the original order. Heap tables retain their existing owner. A short
walk of already evaluated values can now run without allocating a
callback or a cursor on the heap. Forcing a suspended value or
constructing a table can still allocate.

Only start sharing earlier for live, unique inference in an active
comparison after its 4,096-step warmup, when a solve has advanced the
comparison stamp and a fresh table scope matches the current solve.
Start on visit 33 with one four-way bucket. Search by identity without
hashing. Keep completed subtrees costing at least eight steps including
the root. Reuse the existing [replacement queues](2160_bound_queues.md).
A walk that has spent more than 256 steps switches to the regular
256-slot table on its next lookup. Each miss publishes to the exact
pair it probed. A replacement can lose a hit, but an unfinished parent
cannot write into the new table. Keep the original lifetime, rollback
and early-exit rules. The capacity limits references, not graph size.

Walking n unshared nodes is still linear in n. While an exact subtree
bound remains available, k more reads use k charged visits and at most
four identity comparisons per read. The thresholds are empirical.
The [private walk](1942_private_transport_bounds.md) still starts with
256 unshared visits. No new history or generated code is needed for
these decisions on the current inputs. Leave EvalJIT admission and
RuntimeJIT unchanged, following the owner's *Dependent JIT Language
Specification v0.1*, sections 9.4, 14.7 and 22.4.

## Evidence

The [census and comparisons](../bench/history/2026_12_18_level_visits/README.md)
show why the policies go together. Starting a full table early saved
more steps but added 4.14 GB of cumulative allocation for almost no
instruction saving. Cheap visits and a single initial bucket saved
58,944,126 steps, 3.94% of instructions and 39.99 GB of cumulative
allocation at equal progress. The bucket itself adds 108 MB over
cheap visits alone. Woset Simulation is still incomplete.

[TransportScope](../../agda-oxide/semantics/core/eval/eval_limits.agda)
specializes the abstract live-slot bound and ceiling to a singleton.
It assumes accurate live contributions. [Evaluator tests](../../agda-oxide/semantics/core/eval/eval_limits_test.ml)
cover step and depth exhaustion and the short walk allocation budget.
[Line tests](../../agda-oxide/semantics/core/unify/unify_line_bounds_test.ml)
cover the new thresholds, replacement, ceiling hits and scope restoration.
These checks do not prove the implementation refines the model.

## Open question

Many full closure walks end in a descending sequence of bare variables.
Can the producer supply a cheap witness of the bound for the entire
suffix without keeping the environment alive or inspecting a suspended
operand? A matching first level alone gives no guarantee about the tail.
