# Pairs in iterative sets

[711 prior files](../2026_12_13_bouquet/README.md) plus six checked
paths give at least 717 of 1,257 files (57.04%) on Cubical f92da774.
Agda 2.8.0 and all four Ag2O evaluators checked the original sources.
Run `ag2o check --jobs 1 --include ROOT --diagnostics compact
ROOT/Cubical/Data/IterativeSets/PATH` at default limits.

| Path | Definitions |
| --- | ---: |
| UnorderedPair/Base.agda | 51 |
| UnorderedPair/Properties.agda | 8 |
| Union.agda | 17 |
| Bool.agda | 2 |
| Properties.agda | 4 |
| OrderedPair.agda | 10 |

The first module previously stopped at line 44. Initial follow-up
runs on Sigma, Pi, Sum and W exhausted their checking budgets.

## Cost of comparing copattern parameters

Use the [two-field test](../../decisions/1122_shared_copattern_parameters.md)
with `build n .other = n`, omit the unused skip alias and repeat the
goal with 256 distinct names. Supply `n` for the hole in each body.
Both builds checked 264 definitions. On Apple Silicon, run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact packed.agda`
in reference mode. Warm up once per build and alternate order for
[eight pairs](pairs.csv). Median time was unchanged at this resolution.
Instructions and peak memory increased slightly.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| ce2a7832 | 0.02 | 0.01 | 20,267,008 | 199,168,032 |
| Shared parameters | 0.02 | 0.01 | 20,283,392 | 199,288,006.5 |
