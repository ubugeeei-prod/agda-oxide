# Indexed motives in Sn.Properties

The original at Cubical f92da774 stopped at 451:63 with an ambiguous
constructor. With the [motive and inversion changes](../../../decisions/1152_sn_properties.md),
test656 checks all 64 definitions using the default limits. Use the
checkout as ROOT and substitute each evaluation mode in this command.

```sh
ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/HITs/Sn/Properties.agda
```

| Mode | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 29.65 | 23.68 | 1,564,213,248 |
| cached | 24.57 | 22.69 | 1,763,999,744 |
| projection | 25.16 | 22.58 | 1,710,964,736 |
| native | 28.74 | 22.97 | 1,761,886,208 |

These are individual serial checks under concurrent load.
Agda 2.8.0 checked the original using the package flags and cached
dependencies. We ran separate builtin-only examples with
`--double-check`. The wedge example failed with each change applied
alone and passed with both. All four modes agree with Agda on that
example and reject the wrong sphere, a wrong index and a hole in
the resulting level. They also reject an abstract unfolding, a wrong
endpoint and a predecessor with no determining equation.

A variant using explicit `0 0` indices and qualified `S.base` still
leaves an implicit argument unsolved in both builds. Agda accepts
that variant. Writing the motive and the truncation level explicitly
lets both builds check it.

## Library checks

The [previous 761 modules](../2026_12_14_sequential_colimit/README.md)
and the seven additional checks below bring the total to 768 of
1,257 (61.10%). The integration build also charges each clause
examined by the constructor guard. Every row passed separately
with the default budget.

| Module | Definitions |
| --- | ---: |
| Cubical.HITs.Sn.Properties | 64 |
| Cubical.HITs.Sn | 0 |
| Cubical.Homotopy.Freudenthal | 22 |
| Cubical.Homotopy.HSpace | 109 |
| Cubical.HITs.SphereBouquet.Base | 4 |
| Cubical.HITs.RPn.Base | 85 |
| Cubical.HITs.RPn | 0 |

Sn and RPn re-export checked modules. Two further checks still
fail. Sn.Multiplication stops at 157:5 and Hopf at 123:19.

## Equal-output control

Substitute `Cubical/Functions/Fibration.agda` in the command above
using reference mode. Both builds produced byte-identical output
with 30 definitions. We used `/usr/bin/time -l` on Apple Silicon,
one warmup pair and [eight measured pairs](pairs.csv) of fresh
processes in alternating order. test653 includes the sequential
colimit work. test656 adds the indexed motive and constructor changes.

| Build | Median wall s | Median user s | Median peak RSS bytes | Median retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test653 | 0.360 | 0.310 | 52,920,320 | 2,035,799,841 |
| test656 | 0.355 | 0.300 | 53,272,576 | 2,040,023,026.5 |

Median peak RSS increased by 344 KiB and retired instructions by
0.21%. The small elapsed time difference under load is insufficient
to establish a speedup.
