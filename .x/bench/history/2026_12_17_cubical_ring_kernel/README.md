# Checking ring kernels and the polynomial re-export

The [new roots](additions.txt) bring Cubical f92da774 from
[915](../2026_12_17_cubical_cohomology/checked.txt) to [917 of 1,257](checked.txt) (72.95%).
The previous roots retain their original evidence.

CommRing.Kernel checks 29 definitions. The Typevariate entry point
publicly re-exports Base and Properties. Its own count is zero and its
imports already appear in the previous list. The separate CommAlgebra
polynomial module still exhausts its budget in Ring.Properties at 320:27.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `c78537889` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
