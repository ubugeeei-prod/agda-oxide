# Check the dependencies of solved maps beyond the readback limit

A bounded readback can stop at 1,024 visits without seeing a
metavariable. A long transport proof beside a unary witness then
returns for settlement at each declaration. For two such obligations
in Circle.Induction a diagnostic run spent 18,234 steps just forcing
each solution after the declaration released its instances.

For the existing bounded pair shapes in ordinary unique inference,
inspect the original solved application before keeping it pending.
Use the dependency walk for [distinct blocked fields](3584_distinct_blocked_dependencies.md).
It covers the solution, arguments, local definitions and captured
values. Keep the obligation on any unknown dependency, cycle or
exhausted scan. Adoption and field type checking still run. The check
retains no value across declarations.

The new case passes the readback cutoff with a closed proof before
the last field. It checks an open capture, its assignment and
rollback, an open argument, a transaction and an opaque block in
four evaluators. The focused suite passed 205 metas cases and one
level differential. The incremental check passed 8,837 native tests and
477 specifications. All four evaluators accepted the 42 definitions
of agda-unimath's subfinite-indexing.

With one job, reference evaluation and `OCAMLRUNPARAM=o=25` the
release reached 581:62 in Circle.Induction (55.61 user seconds and
1,276,919,808 bytes peak RSS). The [previous run](3690_rigid_comparison_cost.md)
stopped at 345:31. Both exhausted the default budget. No inventory
change. Which comparisons are still repeated during conversion?

See the [control measurements](../bench/history/2026_12_23_solved_map_dependencies/README.md).
