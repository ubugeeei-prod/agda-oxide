# Reduction in the graded heap and typed instance comparison

The [previous ledger](../2026_12_15_sealed_let/README.md) and the two
disjoint additions below total 3,469 distinct paths in 47 projects.
Bytewise comparison with the pinned manifest found no extra paths.

- [Graded.Heap.Usage.Reduction](additions.txt) brings Graded Type Theory to
  273 of 472. At fbe73619 with standard library 2a5a0dec, Agda 2.8.0
  accepted the root with --no-default-libraries and both pinned libraries.
  The e65791e2f checker reported 2,079 definitions in each of reference,
  native, cached and projection using check --jobs 1 --diagnostics compact
  with both include roots. This root was absent from the earlier ledger.
- [Seven roots](../2026_12_15_typed_instance_witnesses/additions.txt) bring
  stdlib-classes to 84 of 98. See the [typed witness checks](../2026_12_15_typed_instance_witnesses/README.md)
  for upstream results and individual default-budget runs.
