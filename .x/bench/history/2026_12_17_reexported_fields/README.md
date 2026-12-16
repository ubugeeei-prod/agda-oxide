# Checking Boolean rings with reexported fields

The [new roots](additions.txt) bring Cubical f92da774 from
[941](../2026_12_17_integer_matrix_imports/checked.txt) to [946 of 1,257](checked.txt) (75.26%).
The previous roots retain their original evidence.

[Decision 2330](../../../decisions/2330_reexported_fields.md) records
how the receiver is supplied at BooleanRing.Base line 53. The public
BooleanRing module exports Base and declares no additional definitions.
Agda 2.8.0 and the four modes agreed on three positive and six negative
standalone examples, including a computation on a different receiver.

The reference controls retained their results. Instructions decreased slightly
in NormalForm and increased in Normalization. These are single runs under different
concurrent loads. They do not establish an elapsed time improvement.

| Control | Definitions | Real seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| NormalForm before | 112 | 71.60 | 66.70 | 1801469952 | 598411082979 |
| NormalForm after | 112 | 83.27 | 69.03 | 1825193984 | 598380991062 |
| Normalization before | 193 | 84.17 | 78.62 | 2226667520 | 713897755923 |
| Normalization after | 193 | 94.17 | 80.08 | 2119696384 | 714245738529 |

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `3426eff4c` plus this change with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
