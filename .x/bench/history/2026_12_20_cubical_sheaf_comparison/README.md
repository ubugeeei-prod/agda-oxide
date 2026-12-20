# Compare unused parameters of lazy copatterns

The [change](../../../decisions/2882_sheaf_comparison.md) checks all 215 definitions in
ComparisonLemma, completing DistLatticeSheaf. This brings the cumulative
upstream Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f ledger
from [1,051](../2026_12_20_cubical_sheaf_cones/checked.txt) to
[1,052 of 1,257](checked.txt) (83.69%). Pinned counts are unchanged.

[Fresh release processes](integration.tsv) used all four evaluation
modes with one job, compact diagnostics, the default budget and
`--include .`. Agda 2.8.0 accepted the [same file](sources.sha256) in
a separate export and double checked the local specification. The
native suites passed 1,388 named cases and `@lint`.

[Two ABBA sequences](controls.tsv) on DistLatticeSheaf.Extension
compared 8f65dd666 (A) with this change (B) in reference mode under
the same settings. All eight checked 261 definitions. Mean user CPU
regressed from 8.698 to 10.258 s and maximum RSS from 596,918,272
to 669,499,392 bytes. Other checks ran concurrently. In a separate
trace, 1,485 analyses of the RightKan diagram spent 6,804,594 steps
in the field comparison.
