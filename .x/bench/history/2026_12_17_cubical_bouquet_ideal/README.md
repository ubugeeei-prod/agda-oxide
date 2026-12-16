# Checking algebra ideals and bouquet properties

The [new roots](additions.txt) bring Cubical f92da774 from
[917](../2026_12_17_cubical_ring_kernel/checked.txt) to [919 of 1,257](checked.txt) (73.11%).
The previous roots retain their original evidence.

CommAlgebra.Ideal checks 31 definitions. Bouquet.Properties imports
the previously checked SphereBouquet and checks another 22 definitions.
Both results agree across all four modes. No imported file contributes
a second time.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `c78537889` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
