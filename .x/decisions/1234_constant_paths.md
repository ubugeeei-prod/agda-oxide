# Reuse checked subtrees and constant path components

[The preceding Glue experiment](1227_glue_opening.md) left 8,677
readbacks at the first Woset guard. Looking through the final argument
of a captured neutral definition removes 8,515 of these. The transport
[bound traversal](0984_operand_bounds.md) already visits every applied
argument. Check only the first application in the reversed spine, by
physical identity, under the existing live mask and capture limits.
Do not search through a projection or follow a solved meta.

## Keep independent bounds across collisions

The largest sampled sources of work were conversion, case bodies and
finding a fresh rigid variable. Different dependent values share long
prefixes. A single entry per hash slot let an unrelated comparison evict
a completed bound useful on the next visit.

Keep the same 256 slots per active scope. Partition them into 64 buckets
of four, most recent insertion first. Check identity on every hit. Charge
the step and depth before lookup. Insert a result only after computing
it from zero and paying for at least one further step. This leaves the
table available for nontrivial subtrees. A recursive walk may change
the bucket, so move its current entries only after the walk returns.
Keep the original single-traversal filter outside a reusable scope.
The solution counter, rollback, capture and rewriting guards stay intact.

Pass state explicitly to the record predicates. Keep the slot search
outside the mutually recursive walk and the lookup inside the existing
visit frame. Across six completed inputs this avoids 7,835,248 bytes
compared with capturing the state and adding the extra recursive helper.
Both implementations take the same number of steps.

The [collision test](../../agda-oxide/semantics/core/unify/unify_test.ml) uses
five different rigid bounds behind identical hash prefixes. It exercises
both retention and eviction. The `TransportScope.merge-fresh` lemma still
applies to an exact stored bound. Bounding the lookup and identifying
the right subtree remain runtime obligations.

## Select a field before opening a constant path

After exposing a captured path lambda at the interior point, inspect one
projection of a registered path application. Require a captured visible
function applied to a pair as its last argument. Check the current tree
for exactly the supplied plain binders followed by the point binder and
a return of slot one. At any interior point the result is that same pair.
Validate the [field plan](1024_resumed_fields.md) and select the first
or second component. Each guard checks at most 32 binders including the
point or receiver. Keep the original transport arguments on a stuck
result. Explicit endpoint applications still select their own endpoints.

For [Glue](0678_glue_transport.md), bind the base type and its level
directly if both occur by identity in the validated environment tail.
Every value in this tail is independent of the fresh point. Otherwise
abstract both lines as before. A constant applied record can stay
suspended under the [same head check](1200_suspended_record_families.md)
as a syntactic application. Check every elimination and the exact
positive parameter count, with at most 32 applications.

[ConstantPathField and GlueEndpoints.constant](../../agda-oxide/semantics/core/eval/eval.agda)
prove the binder and fixed-environment equations under their stated
premises. The [executable tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise both fields, stale plans, visibility, arity, constant and variable
base lines, and all four evaluator modes. Full refinement of the guard
and readback implementation is open.

These are ordinary reductions and scoped reuse in the common evaluator,
consistent with sections 9.4 and 14.7 of the owner's *Dependent JIT
Language Specification v0.1*. They require no runtime code generation,
target-specific assumption or change to equality or solving policy.

[Measurements](../bench/history/2026_12_14_constant_paths/README.md)
show 8.3% fewer steps and 4.3% less live data through a later assignment.
The full file still exhausts the budget. Which repeated rigid applications
in the remaining comparison work can be discharged before opening more
closures while preserving every solving decision?
