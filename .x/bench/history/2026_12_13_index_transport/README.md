# Transported identity proofs and level inference

With the [indexed transport rules](../../../decisions/1071_index_transport.md)
the checker accepts Cubical.Data.Equality.S1 (16 definitions)
and Cubical.Data.Equality (a re-export) at f92da774. The former
had stopped at line 88. Its private tests cover the constant loop,
one turn, two turns and three inverse turns.

The [cumulative list](checked.txt) adds 29 files to the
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

## Category imports at 3e4cc94b

The [first batch](first.txt) includes the three checks above.
All 22 files passed in one reference invocation with five jobs and
empty stderr. The names and order also match the imports in Checked392
(SHA-256 `1f68b38d2106db150e9957a0d9a18b5c16f57fe365307976355f4edcfd96d98c`).
Agda 2.8.0 accepted that importer in ordinary mode. Run both checks
with the same roots and options as above, in list order.
Among the initial 25 candidates HoTT-UF failed at line 93, and two
checks reached an unsolved argument in Instances.Discrete at line 53.

In the same build, reference, native, cached and projection evaluators
replayed the previously successful 171 Cubical v0.9 and 103 agda2hs
source paths with two jobs and identical success lines. The standard library replay
also succeeded on all 1,187 files in reference mode. The two batches
of 1,024 and 163 paths used three jobs. The success and warning streams
matched the [previous run](../2026_12_13_truncated_types/projects.md#reproduction)
byte for byte.

## Category imports at d4f9f8c4

The [second batch](second.txt) passed in one reference invocation
with four jobs and empty stderr. The definition counts in list order
were 13, 66, 26, 75, 8, 77 and 0. Agda 2.8.0 accepted the same
seven imports in ordinary mode in Checked394 (SHA-256
`c0722f80e39ff3f8320c58030c07585fa309a2f56d37cfa1753cb1bdf18fcaf5`).
Use the same roots and options as above. The cumulative total is a
lower bound across builds.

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
[unify.agda](../../../../agda-oxide/semantics/core/unify/unify.agda),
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
