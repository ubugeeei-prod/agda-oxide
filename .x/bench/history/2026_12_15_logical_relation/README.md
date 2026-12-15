# Logical relation and class modules

The [previous ledger](../2026_12_15_more_graded_usage/README.md),
[logical relation](../2026_12_15_local_module_exports/additions.txt),
[SeparationAlgebra](../2026_12_15_record_method_inference/additions.txt)
and [four more paths](additions.txt) give 3,488 distinct entries in
the 9,424-module manifest.

- Graded Type Theory reaches 282 of 472. The [local open fix](../2026_12_15_local_module_exports/README.md)
  also allowed Properties.Kit (873 definitions) and Properties.Whnf
  (751). At 9a4cbf633 Properties.Primitive passed with 2,246. All four
  roots passed upstream Agda 2.8.0 and gave byte-identical output in
  reference, cached, projection and native using one job, compact
  diagnostics, pinned fbe73619 and standard library 2a5a0dec, and
  default resource limits.
- stdlib-classes reaches 93 of 98. See the [record method replay](../2026_12_15_record_method_inference/README.md)
  for Class.SeparationAlgebra (24 definitions) and the
  [constructor trial](../../../decisions/2061_overloaded_constructor_instance_constraints.md)
  for Test.Functor (13). Both passed upstream and in all four modes.
