# Select installed sibling fields in prefix applications

The [change](../../../decisions/2881_sheaf_cones.md) adds [two files](additions.txt) to the upstream
Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f ledger, from
[1,049](../2026_12_20_cubical_rezk_construction/checked.txt) to
[1,051 of 1,257](checked.txt) (83.61%). Pinned counts are unchanged.

[Fresh release processes](integration.tsv) checked Base (303 definitions)
and Extension (261) in all four modes with one job, compact diagnostics,
the default budget and `--include .`. Agda 2.8.0 accepted the same
[sources](sources.sha256) in a separate export, including Extension as
an import of ComparisonLemma. The local release checks passed 1,386
named cases and `@lint`.

[Two ABBA sequences](controls.tsv) compared release builds before
(A, 881b9c5cb) and after (B) on KleinBottle.Properties, reference
evaluation with the same settings. All eight runs checked 34 definitions.
Mean user CPU was 3.378 and 3.150 s, maximum RSS 315,326,464 and
311,574,528 bytes respectively. Other checks ran concurrently, so
these measurements serve as a regression control.
