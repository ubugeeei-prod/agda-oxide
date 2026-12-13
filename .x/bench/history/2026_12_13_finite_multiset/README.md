# Local path proofs in finite multisets

At [upstream f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
check the [12 roots](targets.tsv) that reached FiniteMultiset.Properties
line 139. The [point clause change](../../../decisions/1022_point_with.md)
admits five. Five more reach AssocList.Properties line 197, one needs
lossy unification and one stops in Structures.Relational.Maybe.

The [389 paths](checked.txt) include the [previous 384](../2026_12_13_remainder/README.md).
All passed together with three workers. Agda 2.8.0 accepted the same
set using the [importer procedure](../2026_12_13_reflected_set/README.md)
with Checked115, SHA-256
`a35dc844fb85eaedb914ff4241f812e0be6c6aeb864810b154451824dfcaf6cd`.
Reference, cached, native and projection evaluation gave identical
stdout for the five additions in sorted order with two workers.
The definition counts were 71, 48, 0, 43 and 52. The zero is a
re-export with checked imports. All four modes also reproduced the
[pinned hashes](../2026_12_13_package_coverage_14b8bc83/README.md#evaluator-batches)
for 171 Cubical and 103 agda2hs roots.

## Equal-output control

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Base and HITs.Localization.Properties in order.
Both builds reported eight and one definitions with identical stdout.
Across [eight pairs](pairs.csv), median wall time changed from 990 to
980 ms and user time from 920 to 910 ms against b919999f.
Median peak RSS changed from 115,007,488 to 114,835,456 bytes.
Instructions increased 0.27%. Other corpus checks ran concurrently.
