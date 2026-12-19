# Preserve written family names in copattern goals

The [constructor telescope](../../../decisions/2768_copattern_goal.md)
restores the restricted goal at Structures.FinSet:118:37. A fresh
reference check now stops at 139:36 on an unsolved constraint.
This file remains outside the totals. All ten selected elaboration
suites passed, including 145 metaprogram cases and the reflection
differential test.

[ABBA ABBA](controls.tsv) compared 3470e69a7 (A) with the change
(B) on Structures.FinOrd. Each fresh release reference process
checked 55 definitions with one job and default limits. Mean user
time increased from 8.168 to 8.215 seconds and maximum peak RSS from
545,931,264 to 546,226,176 bytes. Builds ran concurrently.

Separately, a [replay](replay.tsv) of the previous 425 Cubical Mini
paths at 7af44ad4a completed 1,700 fresh one-job release checks under
the [same package settings](../2026_12_19_cubical_mini_quotient_export/README.md).
Reference, cached, native and projection agreed on every definition
count. That replay predates the finite ordinal and reflection changes.
