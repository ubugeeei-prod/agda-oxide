# Recover an inferred map after comparing singleton indices

At Squash:329 the [typed comparison](3657_singleton_function_parameters.md)
identified the two singleton indices. Ordinary conversion had stopped
before comparing the inferred map with the projection of congruence.
In the typed neutral comparison, try solving a flexible application
against a rigid variable application. Commit only a complete match.
The existing trial discards assignments and delayed constraints if
the match fails or has to wait. Both sides still need to agree at
later uses.

The new test accepts the projected map and rejects a different constant
map. Agda 2.8.0 and all four modes also reject controls with a relevant
data field or with eta disabled. One further Agda example with the two
sides of the inner equality reversed still fails in all four modes.
Can the later direct application solve the earlier nested call without
leaking provisional constraints?

The 655 focused cases, 9,324 workspace tests, 477 safe specifications
and both Equality tactic controls passed. Mean user CPU changes were
within 1.5% in both rounds. The reference run of Squash completed
3,564 definitions. Require all modes before adding it to coverage.

See the [control measurements](../bench/history/2026_12_23_inferred_maps_at_singletons/README.md).
