# Circle composition and nested faces

[Composition and boundary checks](../../../decisions/1034_circle_composition.md)
add eight modules to the [previous 467](../2026_12_13_conatural_paths/README.md). The
[individual checks](targets.tsv) used one worker per root at f92da774.
S1.Base checked 86 definitions, S1.Properties 10, S1 zero, Susp.Base
75, Sn.Base 5, Join.Base 20, Truncation.Base 10 and
Experiments.ZCohomologyOld.Base 5. The four remaining checks reached
Pushout.Base line 144, Torus.Base line 38 or Susp.LoopAdjunction line 24.

Agda 2.8.0 checked the [475 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked182 and SHA-256
`3bc8c737cdfd898a0f602395ae1bf5b93df28e53435ef07c1168809ff6b25d1d`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and HITs.S2.Base. Both builds
printed 52 and 4 definitions with identical output. Against d7d6dda1
(the same processor as e19e08a6) across [eight pairs](pairs.csv),
median wall time rose from 1,105 to 1,110 ms and user time stayed at
1,030 ms. Median peak RSS moved from 130,105,344 to 129,998,848 bytes.
Median retired instructions rose by 0.25%. Other checks ran concurrently.
