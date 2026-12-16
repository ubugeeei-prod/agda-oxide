# Checking variable patterns in a local lambda

The [new roots](additions.txt) bring Cubical f92da774 from
[936](../2026_12_17_local_path_lambdas/checked.txt) to [937 of 1,257](checked.txt) (74.54%).
The previous roots retain their original evidence.

[Decision 2328](../../../decisions/2328_pattern_lambda_types.md) records
the check that previously failed at Smith.NormalForm line 112.
Elementaries and Diagonalization gave equal reference results on the
[previous build](../2026_12_17_local_path_lambdas/integration.tsv) and
the new one. The extra instructions and peak memory are included below.
Each measurement is one sample under load.

| Control | Definitions | Real seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Elementaries before | 247 | 80.73 | 78.45 | 2142404608 | 712175856353 |
| Elementaries after | 247 | 86.78 | 80.07 | 2142765056 | 712390603717 |
| Diagonalization before | 221 | 91.35 | 85.20 | 2198355968 | 711620737993 |
| Diagonalization after | 221 | 87.25 | 80.09 | 2293022720 | 712499290458 |

The [measurements](integration.tsv) include imports and startup on a
shared Apple M2 Max. Each mode ran in a fresh process using the release
build of `17bc11e17` plus this change with pinned OxCaml and the default per-module budget.
From the package root run
`ag2o check --jobs 1 --include . --diagnostics compact --eval-mode MODE FILE`.
Agda 2.8.0 checked the [same files](sources.sha256) in a separate checkout
with `agda --no-default-libraries FILE`.
