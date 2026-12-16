# Checking the Sigma representation of rationals

The [new roots](additions.txt) bring Cubical f92da774 from
[938](../2026_12_17_mixed_projection_arguments/checked.txt) to [939 of 1,257](checked.txt) (74.70%).
The previous roots retain their original evidence.

All four modes checked 213 definitions in SigmaQ.Base. The reference
run took 358.99 seconds including imports and used 4,056,285,184 bytes of
peak resident memory. Rationals.Properties exhausted its budget in
Ring.Properties and is excluded.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `1cc8ee042` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
