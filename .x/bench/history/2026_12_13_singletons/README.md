# Singletons in iterative sets

[706 earlier paths](../2026_12_13_path_helpers/README.md) and
these three give at least 709 of 1,257 files (56.40%) on Cubical
f92da774. Agda 2.8.0 and all four evaluators checked the sources.
Use default limits with `ag2o check --jobs 1 --diagnostics compact
--include ROOT ROOT/Cubical/Data/IterativeSets/PATH`.

| Path | Definitions |
| --- | ---: |
| Singleton/Base.agda | 25 |
| Unit.agda | 3 |
| Singleton/Properties.agda | 4 |

## Cost of projecting a retained call

On Apple Silicon, use the above reference command under
`/usr/bin/time -lp`. The [initial runs](pairs.csv) compare 4d024077
(test466), a rejected attempt to capture a constant line (s467a)
and 5a739f23 with [retained projections](../../../decisions/1113_retained_projection.md)
(s467b). The first two exhausted the budget in Singleton.Base after
58.74 and 59.70 user seconds. The third checked it in 0.56 user
seconds. Those outcomes do not measure equivalent work.

For equal output, take the first 49 lines of Singleton.Base, rename
the module and inline the library options. Both checked 23 definitions.
The other controls checked IterativeSets.Base, FiniteMultiset.Properties
and S2.Base. Median user times changed by at most 0.01 s.

The synthetic control uses a pair of natural numbers, a record field
returning the partially applied pair builder, and a proof that projecting
the first component returns its argument. The second component branches
twice per successor at depth 20. Both builds reject changing the expected
variable to zero. Agda also accepted the positive case with safe double
checking. Repeat on 5a739f23 and the projection change, using the same
file and an alternating order after warmup. Both checked 21 definitions.
[Eight pairs](combined.csv) gave these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 5a739f23 | 0.445 | 0.43 | 18,350,080 | 5,336,427,994 |
| Retained projections | 0.23 | 0.22 | 18,120,704 | 2,721,948,551.5 |
