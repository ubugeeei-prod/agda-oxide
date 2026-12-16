# Checking determinant lemmas, matrices and cohomology

The [new roots](additions.txt) bring Cubical f92da774 from
[924](../2026_12_17_cubical_fields_and_abpath/checked.txt) to [929 of 1,257](checked.txt) (73.91%).
The previous roots retain their original evidence.

Minor and RingSum check 19 and 49 definitions. Determinant.Base
still stops at 601:8 when the solver inspects a withheld reflection.
Matrix.Elementaries, Cohomology.Base and SuspLemmas check 246, 32
and 41 definitions respectively.

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `c78537889` with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
