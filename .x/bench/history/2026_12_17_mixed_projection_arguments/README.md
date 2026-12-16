# Checking mixed projections with unused arguments

The [new roots](additions.txt) bring Cubical f92da774 from
[937](../2026_12_17_pattern_lambda_types/checked.txt) to [938 of 1,257](checked.txt) (74.62%).
The previous roots retain their original evidence.

[Decision 2329](../../../decisions/2329_mixed_projection_arguments.md)
describes the original failure at Smith.Normalization line 145. The
reference controls retained identical counts. These individual samples
include an instruction increase for NormalForm and concurrent work.

| Control | Definitions | Real seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| NormalForm before | 112 | 73.87 | 67.47 | 1825275904 | 597913127607 |
| NormalForm after | 112 | 71.60 | 66.70 | 1801469952 | 598411082979 |
| Diagonalization before | 221 | 87.25 | 80.09 | 2293022720 | 712499290458 |
| Diagonalization after | 221 | 83.85 | 78.57 | 2292269056 | 712387563647 |

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `1397a7d9c` plus this change with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
