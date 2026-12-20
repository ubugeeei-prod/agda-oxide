# Share costly calls when comparing structure paths

The [change](../../../decisions/2887_cubical_path_calls.md) checks 100 definitions in
Algebra.Univalence on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
This brings the upstream ledger from
[1,052](../2026_12_20_cubical_sheaf_comparison/checked.txt) to
[1,053 of 1,257](checked.txt) (83.77%). The pinned inventory is unchanged.

[Fresh release checks](integration.tsv) used one job, compact diagnostics,
`--include .` and the default limits in each evaluation mode. Agda 2.8.0
accepted the [same input](sources.sha256) in a separate export. At
1242e2f04 the reference check exhausted the budget before termination.
Sharing the calls alone still led to full readback on a wall. An
intermediate run exceeded 5 GiB and was stopped. The final release build
used at most 2,114,551,808 bytes.

[Two ABBA sequences](controls.tsv) compared 9ca3954ec (A) to this
change (B) on KleinBottle.Properties in reference mode. All runs checked
34 definitions. Mean user CPU was 2.978 and 2.785 seconds respectively,
with peak RSS of 328,974,336 and 320,454,656 bytes. Other checks ran
concurrently. Loopspace, GradedRing.DirectSumHIT, ZariskiLattice.UniversalProperty
and DistLatticeSheaf.ComparisonLemma passed separate reference checks.
The native suites passed 1,732 named cases and `@lint`.
