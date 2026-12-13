# Nested pushout paths

[Named paths and nested line splits](../../../decisions/1040_nested_pushout.md)
add HITs.Pushout.Base (48 definitions) and HITs.Wedge.Base (20)
to the [previous 479](../2026_12_13_conatural_bounds/README.md).
Check both paths under Cubical f92da774 using
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
All four modes printed identical output. The other five [individual
checks](targets.tsv) stopped at Pushout.Flattening line 47.
Agda 2.8.0 accepted the [481 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked213 and SHA-256
`5f0192d5f5dc26aa63f790e819b5aff9e536d84f2489e95282090c25b7d75b10`.

The four evaluators agreed with Agda 2.8.0 using double checking on
three reduced successes and nine rejections. The tests cover the
constructor, its argument and orientation, a blocked equation retried
after a later argument, an unsolved goal and both nested faces.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and HITs.S2.Base. Both builds
reported 52 and four definitions with identical stdout. Against
bef7a250 across [eight pairs](pairs.csv), median wall and user time
moved from 1,115 and 1,025 ms to 1,100 and 1,020 ms. Median peak RSS
moved from 96,886,784 to 96,419,840 bytes. Median instructions rose
0.11%. Other corpus checks ran concurrently.
