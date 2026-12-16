# Checking cohomology groups and sphere bouquets

The [new roots](additions.txt) bring Cubical f92da774 from
[912](../2026_12_16_cubical_ideal_sums/checked.txt) to [915 of 1,257](checked.txt) (72.79%).
The previous roots retain their original evidence.

[Endpoint inference](../../../decisions/2324_endpoint_types.md) lets
ZCohomology.GroupStructure check all 215 definitions. SphereBouquet.Properties
checks 59 definitions. Its public re-export SphereBouquet checks both imports
and adds no definitions. ZCohomology.Properties still fails at 394:13.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `c78537889` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
