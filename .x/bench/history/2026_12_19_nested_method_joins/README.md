# Rank method levels under two additional binders

The [new comparison](../../../decisions/2770_nested_method_joins.md)
moves the fresh reference check of Structures.FinSet from an
unsolved constraint at 139:36 to restricted reduction at 154:7.
The reduced map example previously stopped at the third binder.
All ten focused elaboration suites passed. No new file is counted.

[ABBA ABBA](controls.tsv) compares 37433cb04 (A) to this change
(B) on Structures.FinOrd. Every fresh reference release process
checked 55 definitions with one job and default limits. Mean user
time changed from 8.235 to 8.143 seconds. Maximum peak RSS rose
from 545,701,888 to 546,521,088 bytes. Other local tests and builds
ran concurrently.
