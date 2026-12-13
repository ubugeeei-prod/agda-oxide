# Grouped path application in Hopf

At Cubical f92da774 the original `Cubical/Homotopy/Hopf.agda`
failed at 123:19 in the baseline build ag2o661. With the
[grouped constructor change](../../../decisions/1156_grouped_path_constructor.md)
on ef3a0630, all four evaluators check 134 definitions with the
default limits. Use the original checkout as ROOT and substitute
each evaluation mode below.

```sh
ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/Hopf.agda
agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness -i ROOT ROOT/Cubical/Homotopy/Hopf.agda
```

| Mode | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 23.09 | 22.57 | 2,225,405,952 |
| cached | 23.74 | 23.07 | 2,216,116,224 |
| native | 23.09 | 22.57 | 2,217,885,696 |
| projection | 22.12 | 21.76 | 1,937,014,784 |

Each row is a single serial run under concurrent machine load. Agda
2.8.0 also accepts the original. On separate builtin-only probes with
`--double-check`, Agda accepts nine and rejects seven. All four modes
agree on the seven rejections and eight acceptances. Four accepted
inputs previously failed. Agda also accepts `(push) x i` with only the
name in parentheses. Both processor builds still reject that form.

## Package progress

The [cumulative list](checked.txt) adds Hopf and
`Cubical/Experiments/Problem.agda` to the
[previous 769](../2026_12_14_indexed_square/README.md). Both passed
with their imports on the guarded build, bringing the lower bound to
771 of 1,257 modules (61.34%). Agda 2.8.0 also accepted Problem,
which contains 42 definitions. The other direct dependents tried,
BrunerieExperiments and KcompPrelims, still stop at 81:3 and 172:15
respectively.

The build with [projection replay](../../../decisions/1158_project_transport_results.md)
on d944ba1f rechecked all 771 paths using 69 original entries and
22 import-only entry points. After integrating a71808a8, Hopf, Problem,
Categories.Instances.Sets and Data.FinSet.Base also passed individually.

## Equal-output controls

We used OxCaml 5.4.0+ox on Apple Silicon and `/usr/bin/time -l` with
the same CLI options in reference mode. Both controls gave identical
stdout between the baseline (`old`) and patched (`guarded`) builds.
For `Cubical/Functions/Fibration.agda` (30 definitions), use one
warmup pair followed by [eight alternating pairs](pairs.csv) of
fresh processes, starting with the patched build.

| Build | Median wall s | Median user s | Median peak RSS bytes | Median retired instructions |
| --- | ---: | ---: | ---: | ---: |
| old | 0.260 | 0.240 | 52,813,824 | 2,035,596,551 |
| guarded | 0.265 | 0.240 | 52,797,440 | 2,036,661,091.5 |

Median wall time increased by 5 ms and retired instructions by
0.052%. Median peak RSS fell by 16 KiB. One additional pair on
`Cubical/HITs/Pushout/Base.agda` (48 definitions) exercises an
import of Hopf that defines the relevant constructor.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| old | 20.39 | 19.95 | 2,045,526,016 | 210,637,387,826 |
| guarded | 20.12 | 19.81 | 2,045,116,416 | 210,612,796,452 |

The single larger pair cannot establish a speedup.
