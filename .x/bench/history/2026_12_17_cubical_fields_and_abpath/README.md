# Checking fields, ring algebras and AbPath

The [new roots](additions.txt) bring Cubical f92da774 from
[919](../2026_12_17_cubical_bouquet_ideal/checked.txt) to [924 of 1,257](checked.txt) (73.51%).
The previous roots retain their original evidence.

Field.Base, RingAlgebras and AbPath.Properties check 355, 9 and 62
definitions respectively. Field and AbPath are public entry points.
Each was checked directly, including its imports. Both introduce zero
definitions of their own.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `c78537889` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
