# Locate the demand for a full Woset solution before optimizing it

Start with the argument type inferred for equivFun during Iso.sec at
Simulation.agda:694. The [assignment profiles](../bench/history/2026_12_13_woset_assignment/README.md)
place 94.8M of 100M steps inside one interrupted full-context assignment.
About 3.20 GB of live heap disappears on unwinding. The allocation
owner is still unknown. The [earlier opening samples](0997_path_observation.md)
can describe work underneath this assignment. Counting those frames
alone cannot identify the request that caused them.

## 1. Attribute the live partial result

Instrument [rename_with](../../agda-oxide/semantics/core/rename/rename.ml#L357)
and its callers on the original input at 8M and 20M first. Separate
the two Σ arguments, the Pi domain, the body under each binder and
the eliminations. Count value visits, completed syntax constructors
and outstanding ancestors separately. Identify closures instantiated
and record lines opened while descending. Charge inclusive steps to
the full assignment and exclusive steps to its innermost active phase.

At the same cuts, estimate the already constructed siblings held by
rename_spine and rename_fields while their next argument is processed.
Cross-check against the live-heap curve. Distinguish repeated visits
to the same value at the same level from fresh evaluations of the same
closure body with different environments. Use bounded weak identity
samples and report evictions. Do not retain the graph for observation.
If most live storage is in closures or the evaluator, follow its owner
before changing the representation of the solution.

## 2. Establish which parts the solver actually needs

At [assign](../../agda-oxide/semantics/core/unify/unify_metavariables.ml#L95) the six
arguments are the context variables in order. Identity saves the
inverse lookup. It does not discharge the occurs check. Test a
read-only scope and occurrence query against ordinary renaming on
smaller completed controls. Include rigid self-occurrences, projected
self-occurrences, occurrences under blocked heads, solved metas,
binder tactics, levels, out-of-scope variables and rollback. Preserve
the difference between a mismatch and a request to retry.

On the original case, measure how much work is needed even without
constructing the solution syntax. Compare allocations and steps to
the same point. If this walk still expands the graph, avoid adding
a second traversal to every successful solve.

## 3. Choose a representation from the evidence

If completed subtrees recur by identity, trial a bounded table local
to one identity renaming. Use the same target meta, binder depth and
solution state, and publish completed results only. Measure the table's
own peak and downstream visits to a shared term. If most values are
fresh, investigate retaining the checked type expression and its
substitution at the operand boundary instead. Start with the declared
domain of WosetPath and the checked arguments. Require a justified
scope, occurs and conversion check before installing any solution.
Measure the cost of forcing that representation when it escapes.

Use the original path on unsupported syntax, rewriting, capture or an
unproved precondition. Never convert an unfinished traversal into a
success. Keep no global cache. The Dependent JIT Language Specification
v0.1 §§4.3–4.4, 6.4, 9.4 and 14.7 distinguish observation, typing
obligations, wake conditions and reuse. In particular, inferring one
component does not authorize comparing dependent fields at unrelated
types.

## 4. Check where the cost moves

Explicit A and direct projection are diagnostic controls. Track
same_spine at line 694 and prune_neutral_arguments at 695 separately.
Require progress on the original input through Iso.sec and its dual
Iso.ret, then the enclosing isWeaklyExtensional≺ and the complete
file. Track completed checks, pending constraints, solutions and
rollbacks. Compare at equal progress as well as at fixed budgets.

For candidates that pass those gates, compare fresh unobserved runs
with the same imports, step cap, declarations, diagnostics, allocation,
CPU and peak RSS. Include the earlier snd controls, the accepted
Cubical inventory and negative cases in all modes. A different stopped
frame is localization evidence. Report any remaining exhaustion as
incomplete.
