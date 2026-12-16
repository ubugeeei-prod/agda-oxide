# Replaying field splits under natural indices

[Decision 2303](../../../decisions/2303_refined_cells.md) checks
the inputs of a field after the natural index fixes their type.
The [runs](runs.tsv) compare the release checker at 2298 (face2)
with the new replay on 11ef3d971 (layer4). The intervening changes
concern editors and tests. Each row is a fresh invocation with one
job, default limits and compact diagnostics, measured by
`/usr/bin/time -lp` on a busy shared M5 Pro.

For Uniform use the datatype, record and base in the new test with
256 copies of the test signature named test1 through test256. Each
copy returns x for both zero and suc in a single .run x clause per
index. SquareNat is the [natural control](../2026_12_16_boolean_edges/README.md).
Both have the same output before and after, 521 and 774 definitions.

| Control | Mean wall | Mean user | Mean peak RSS | Mean instructions |
| --- | ---: | ---: | ---: | ---: |
| Uniform | +43.75% | +25.00% | +1.03% | +0.45% |
| SquareNat | +13.33% | unchanged | +0.97% | +1.03% |

Individual wall times ranged from 0.03 to 0.11 seconds. The control
with no split on the field argument also pays to look for that split.
There is no speed claim. The previously failing split itself has no
equal-result baseline.
