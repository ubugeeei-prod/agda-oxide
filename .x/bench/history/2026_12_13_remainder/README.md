# Remainder and binary search on Cubical

At [upstream f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f),
select the eight files whose [first diagnostic](../2026_12_13_package_coverage_014ef8eb/upstream/cubical.json)
was a lambda mismatch at Data.Nat.Mod line 34. [Individual checks](targets.tsv)
after [instance search](../../../decisions/1018_lambda_instance.md) and
[the helper and inversion changes](../../../decisions/1020_remainder.md)
accept two files. Four exhausted resources and two failed to infer
an implicit argument in QuosetReasoning at line 150.

Data.Nat.Mod checks 188 definitions and Data.Nat.BinarySearch checks
28. The reference, cached, projection and native modes produced the
same stdout on this pair with two workers. The same build also
reproduced the [pinned batch hashes](../2026_12_13_package_coverage_14b8bc83/README.md#evaluator-batches)
in all four modes for 171 Cubical and 103 agda2hs roots.

The [384 paths](checked.txt) include the [previous 382](../2026_12_13_localization/README.md).
All passed together using three workers. Agda 2.8.0 accepted the same
set with the [importer procedure](../2026_12_13_reflected_set/README.md)
under name Checked111 and SHA-256
`a672ad1d3fd56a939cb9c81616c4987f58c026bb29936a8075f1177beff67af8`.

## Equal-output control

Follow the [matched procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on the [Quotient106 prefix](../2026_12_13_lambda_instance/README.md)
and Data.Nat.Order.Inductive in the same process. Both dev builds
reported 47 and 84 definitions with identical stdout. Across
[eight pairs](pairs.csv), median wall time changed from 1,070 to
1,065 ms, median user time stayed at 1,030 ms and median peak RSS
changed from 123,715,584 to 123,379,712 bytes between 3ce41d46 and
the candidate. The differences are within the spread of the samples.
