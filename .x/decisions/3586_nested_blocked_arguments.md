# Read pending siblings after closed arguments

In a dependent pair, the [whole-record probe](3584_distinct_blocked_dependencies.md)
can fail because one field needs another assignment. Preserve readback
order through at most two rigidly blocked applications. Try the same
dependency proof on a nested pair before opening its fields. Restrict
this to the original stable, distinct-head case. Spend at most 16
visits on this optimization. On uncertainty or exhaustion, query the
entire remaining subtree, including any later fields.

A diagnostic walk in Circle.Induction saw a pair under two blocked
applications at 17,781 metas. Its first argument pair was already
closed. Inspecting the next one found an open dependency. The probe
and query used 3,447 charged steps together. The earlier release ran
out of steps on the module.

The new case puts a closed argument of depth 24 before an unsolved
sibling with a readback depth limit of 12. All four modes report the
sibling until it is solved and restore the depth. The focused run
passed 197 metas cases and one level differential. The incremental
check passed 8,779 native tests and 475 safe specifications.

See the [control measurements](../bench/history/2026_12_22_nested_blocked_arguments/README.md).
