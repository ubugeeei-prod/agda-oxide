# Checking Smith imports and integer matrix experiments

The [new roots](additions.txt) bring Cubical f92da774 from
[939](../2026_12_17_sigma_rationals/checked.txt) to [941 of 1,257](checked.txt) (74.86%).
The previous roots retain their original evidence.

Smith imports NormalForm and the normalization algorithm and exposes
the latter's smith function. It has no definitions of its own. This is
a separate package file under the same root accounting as the previous
runs. Experiments.IntegerMatrix checked 78 definitions in every mode.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `f6f611120` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
