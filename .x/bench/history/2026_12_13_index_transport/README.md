# Transported identity proofs and level inference

With the [indexed transport rules](../../../decisions/1071_index_transport.md)
the checker accepts Cubical.Data.Equality.S1 (16 definitions)
and Cubical.Data.Equality (a re-export) at f92da774. The former
had stopped at line 88. Its private tests cover the constant loop,
one turn, two turns and three inverse turns.

The [cumulative list](checked.txt) adds three files to the
[previous 527](../2026_12_13_truncated_types/README.md).
Run agx check on Cubical/Data/Equality/S1.agda,
Cubical/Data/Equality.agda and Cubical/Categories/Category/Base.agda
in that order, with the checkout as include root, compact diagnostics,
reference evaluation and three jobs. All passed with 16, 0 and 54
definitions. With one job the CLI shares one work budget across
all three inputs. That invocation exhausted the budget on the third file.

## Comparison with Agda 2.8.0

The reference, native, cached and projection evaluators agreed with
Agda on 15 reduced cases. Seven passed, including a Boolean family
over the circle, conversion of a transported proof back to a type
path, inverse transport and repeated concatenation. The eight
rejections include changed Boolean results and both neutral shortcuts.
The native tests also compare explicit index fillers, a different loop
at the same point and an omitted correction.

Use the [Cubical importer flags](../2026_12_13_reflected_set/README.md).
Agda accepted Checked391 importing Cubical.Data.Equality.S1,
Cubical.Data.Equality and Cubical.Categories.Category.Base in order.
The importer SHA-256 is
`ecf0f02d966aaa54c119a0838b402f8e41c47f0c3c9ebc25b42fb68160fd1b9c`.
Run this check in ordinary mode. Adding --double-check to the reduced
Boolean example failed with ShouldBePath in the library dependency
Cubical.Foundations.Prelude at line 588.

## Level inference

With the [solver changes](../../../decisions/1072_level_bounds_and_scope.md)
agx accepts the first 23 definitions of foundation.truncations in
a scratch prefix ending after the previously failing application.
The type checker also accepts the reduced UF.Size example with
two different universe parameters. The wrong proof and an example
with an underconstrained level remain rejected.
The full modules exhausted their default budgets in separate runs.
With --max-steps 180000000 the full truncations file passed
(93 definitions, 44.20 s, 2,158,149,632 bytes peak RSS). UF.Size
still exhausted the budget. Neither counts toward default coverage.
Agda 2.8.0 --double-check and agx both accepted
[unify.agda](../../../../agda-oxide/semantics/core/unify.agda),
including the added inference control. agx reports 988 definitions.

## Equal-output control

Repeat the [alternating reference control](../2026_12_13_level_sums/README.md)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
The [eight pairs](pairs.csv) after warmup have identical success
lines (52 and 4 definitions). Other checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 0e2fb3f1 | 1.410 | 1.070 | 130,924,544 | 7,626,116,760 |
| Combined changes | 1.390 | 1.060 | 130,727,936 | 7,627,599,337 |

The instruction median increased by 0.02%. The timing samples overlap.
Keep the changes for compatibility.
