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

## Mutation checks

In a separate checkout of 911a0918 apply each change independently.
Rebuild its Dune test executable and require the named test to fail.

| Mutation | Failing case | Exit |
| --- | --- | ---: |
| Disable the deferred lambda branch of `Definitions.infer_definition` | definitions / should check a local untyped lambda against the enclosing path | 2 |
| Classify every computed numeral as zero in `Unify.clause_head` | instances / should use the computed numeral for clause inversion | 2 |

The first change inferred an ordinary function. The second lost the
successful case where the conversion maps zero to one. Restore the
original files, rebuild and run again. All 22 definition and 78
instance cases passed both before and after the mutations.
The [arm64 and x64 verification reports](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49051839763)
each recorded 4,774 named tests and 138 modules with safe specifications.

## Pinned packages

Use the same clean development executable at 911a0918 for two
runs on Darwin arm64. Allow 30 seconds per file and 65,536 bytes
per stream. Both commands exited 0.

```sh
./x corpus --fixture cubical --jobs 8 --output .tools/pinned
./x corpus --fixture standard_library --fixture agda2hs --jobs 8 --output .tools/other
```

| Comparison with 014ef8eb | Accepted | Rejected | Incomplete |
| --- | ---: | ---: | ---: |
| [Cubical v0.9](compare_cubical.json) | 171 / 1,091 | 920 | 0 |
| [Standard library v2.4](compare_standard_library.json) | 1,187 / 1,187 | 0 | 0 |
| [agda2hs v1.4](compare_agda2hs.json) | 103 / 103 | 0 | 0 |

The three per-file results match the
[combined run](../2026_12_13_package_coverage_014ef8eb/results.json)
byte for byte. Keep its outcome files and cumulative comparisons.
The [unmodified upstream check](checked.txt) uses a different
Cubical revision and remains outside this total.
