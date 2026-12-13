# Truncation and its importers

The [elaboration changes](../../../decisions/1048_truncation.md)
let agx check HITs.Truncation.Properties and its public entry point.
Two modules that import the truncation library also passed. A separate
scan of importers found Structures.Record. These five extend the
[previous 499](../2026_12_13_dunce_cap/README.md).

| Root | Definitions |
| --- | ---: |
| HITs.Truncation.Properties | 163 |
| HITs.Truncation | 0 |
| Axiom.Choice | 15 |
| Algebra.CommSemiring.Instances.UpperNat | 114 |
| Structures.Record | 128 |

On upstream Cubical f92da774, pass the five paths in this order to
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
The reference, native, cached and projection evaluators gave identical
output. Agda 2.8.0 checked the [504 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked256 and SHA-256
`c8829b03b61a0a15ba7bfe3b86c5d47a55389e728208c828d29d6b47eb5dbdb3`.

All four modes also reproduced the 171 accepted Cubical v0.9 roots
and the 103 agda2hs roots from the [package run](../2026_12_13_package_coverage_014ef8eb/README.md).
The upstream additions do not change those totals.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against e80f8cba. The output of HITs.FiniteMultiset.Properties
and HITs.S2.Base matched in all [eight pairs](pairs.csv). Median
wall time rose from 855 to 860 ms, user time from 820 to 825 ms,
and peak RSS from 128,450,560 to 130,891,776 bytes. Median retired
instructions increased by 0.14% from 7.457 to 7.467 billion.
