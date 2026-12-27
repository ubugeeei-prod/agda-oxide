# Depth of finished declarations

Release builds, one job per process and the default step budget of 100 million. The
base is `859183e98`.

`index` of TypeTopology ran out of steps in `MetricSpaces/DedekindReals`, a module that
passes alone. The recorded stack depth of all earlier declarations prevented the reuse of
call results. The record is now
[reset between declarations](../../../decisions/3879_depth_of_finished_declarations.md).

| Module | Base | Now |
| --- | --- | --- |
| `index` | exhausted in `MetricSpaces/DedekindReals` at 877:12 after 193.2 s, 9.03 GB | checks in 258.7 s, 9.03 GB |
| `UF/index` | 59.4 s, 9.87 GB | 59.2 s and 59.6 s, 9.87 GB |
| `Ordinals/index` | 37.1 s and 37.0 s, 1.23 GB | 37.2 s and 37.1 s, 1.23 GB |
| `Locales/index` | 27.9 s and 27.7 s, 0.84 GB | 27.8 s and 27.9 s, 0.84 GB |
| `DedekindReals/index` | 23.3 s, 1.02 GB | 23.3 s and 23.4 s, 1.02 GB |

The other modules were run twice with each build, in turn, and `index` once. The machine
was slower than the one in the
[previous record](../2026_12_28_named_large_images/README.md).

`index` has a small margin. With `--max-steps` at 80 million it stops in
`Locales/UniversalPropertyOfPatch` at 1403:35. Limits between 80 and 100 million were not
tried.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,062 within 480 s, and 11 more with five jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

## Counts

[One module](additions.txt) brings the [cumulative count](current.txt) of the 47
additional projects to **6,660 of 6,739** (98.83%), or 70.67% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,633 of 12,343 (69.94%).

TypeTopology reaches 1,032 of 1,035. The other three need `--type-in-type`, which the
checker does not support: `Unsafe/index`, `Unsafe/Type-in-Type-False` and
`AllModulesIndex`, which imports the first.
