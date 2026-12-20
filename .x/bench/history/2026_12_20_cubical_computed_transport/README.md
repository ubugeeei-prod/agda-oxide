# Keep computed transports visible during call sharing

The [change](../../../decisions/2891_computed_transport.md) restores 68 definitions of Data.Fin.LehmerCode
and preserves all 100 definitions of Algebra.Algebra.Univalence at
Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f. Both files are
already in the [1,056-file ledger](../2026_12_20_cubical_ordinal/checked.txt).
Agda 2.8.0 checked both sources in a separate export.

[Fresh release processes](integration.tsv) used the four evaluators,
one job each, compact diagnostics, `--include .` and default budgets.
The permutation passed at 9ca3954ec, exhausted the 100 million steps
at fcfb599e0 and passed here. The lint alias and 1,733 named native
cases passed. Checks ran concurrently.

[Two ABBA sequences](controls.tsv) on KleinBottle.Properties checked
34 definitions per run. Mean user CPU was 3.535 s at d964c01c1 (A)
and 3.4825 s here (B). Peak RSS was 321,781,760 and 322,371,584
bytes. These builds also differ by c67a99c4e's index refinement.

[Two more ABBA sequences](variants.tsv) checked LehmerCode with
both candidates built on c67a99c4e. Limiting sharing to line scopes
and calls whose first argument is rigid (A) also passed both files
in all four modes. Its mean reference user CPU was 16.0675 s and
peak RSS was 384,368,640 bytes. Exposing the computed values (B)
used 5.895 s and 365,707,264 bytes.
