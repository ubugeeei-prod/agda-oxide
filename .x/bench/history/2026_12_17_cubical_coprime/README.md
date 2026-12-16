# Checking coprimality and integer matrices

The [new roots](additions.txt) bring Cubical f92da774 from
[931](../2026_12_17_projected_path_motives/checked.txt) to [934 of 1,257](checked.txt) (74.30%).
The previous roots retain their original evidence.

After [pruning unused projections](../../../decisions/2326_projected_path_motives.md),
Int.GCD checks 16 definitions, Nat.Coprime checks 89 and
IntegerMatrix.Base checks 107. Data.Rationals.Properties still
exhausts the Ring.Properties budget at 320:44.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `1cc8ee042` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
