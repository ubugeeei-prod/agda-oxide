# Usage, pattern lambdas and binding holes

The [previous ledger](../2026_12_15_graded_specializations/README.md)
and the three disjoint groups below account for 3,482 distinct paths.
All are in the 9,424-module inventory of 47 additional packages.

- [Three usage roots](additions.txt) bring Graded Type Theory to
  278 of 472. Agda 2.8.0 accepted each with the pinned library file
  and no default libraries. Using fbe73619 with standard library
  2a5a0dec, the e65791e2f checker returned the same output with
  reference, cached, projection and native at the default budget.
  The three check --jobs 1 --diagnostics compact runs per mode
  reported 2,062, 1,076 and 858 definitions in list order.
- [Six more class modules](../2026_12_15_final_pattern_lambdas/README.md)
  at 86799601f bring stdlib-classes to 91 of 98.
- [UnivalentClosureProperties](../2026_12_15_type_topology_mixfix_binders/replay.tsv)
  at f5d318f7c brings TypeTopology to 432 of 1,035.
