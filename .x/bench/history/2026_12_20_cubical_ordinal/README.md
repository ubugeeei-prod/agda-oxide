# Recover a projected carrier before a local split

The [split change](../../../decisions/2889_projected_split_domain.md) checks all 70 definitions of Data.Ordinal.Properties
and its re-export Data.Ordinal (zero local definitions) on Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Agda 2.8.0 accepted the
[inputs](sources.sha256) in a separate export. The previous build
failed at the first constructor pattern on line 73 in all four modes.

[Fresh release processes](integration.tsv) ran with one job each,
compact diagnostics, `--include .` and the default budgets. The two
[additions](additions.txt) move the [previous 1,054](../2026_12_20_cubical_simulation/checked.txt)
to [1,056 of 1,257](checked.txt) (84.01%). This cumulative ledger
keeps earlier evidence. Rechecking Data.Fin.LehmerCode separately
exposed a step exhaustion at fcfb599e0 already present before this
split change. The pinned inventory is unchanged.

[Two ABBA sequences](controls.tsv) on KleinBottle.Properties used
reference mode with 34 definitions each. Mean user CPU was 3.105 s
at fcfb599e0 (A) and 2.950 s here (B). Peak RSS was 322,158,592 and
321,126,400 bytes. Other checks ran concurrently. The lint alias and
1,733 named native cases passed.
