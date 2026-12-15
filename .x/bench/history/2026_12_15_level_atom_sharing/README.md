# Sharing universe maximum atoms

Compare release evaluator builds of `2d1cae535` and that revision plus
[the insertion change](../../../decisions/1467_share_dominated_level_atoms.md).
Both ran with the pinned OxCaml 5.4.0+ox and Dune 3.22.2 on an Apple M5 Pro
with macOS 26.4.1.

[The evaluator workload](level_join.ml) makes both inputs before timing
calls to `Eval.level_maximum`. Each process warms up for 1,000 calls and
checks that the quoted result has the expected atoms, order, and offsets.
Seven process pairs per workload alternate their order. The table gives
the median for each build. Managed bytes come from `Gc.allocated_bytes`,
and CPU time comes from `Sys.time`.

| Join | Iterations per sample | CPU ns/join, base → candidate | Bytes/join, base → candidate | Steps/join, both |
| --- | ---: | ---: | ---: | ---: |
| 32 atoms dominate 32 overlapping atoms | 40,000 | 4,378 → 3,789 | 25,408 → 64 | 528 |
| 32 atoms joined with a distinct atom | 250,000 | 334.5 → 326.8 | 1,648 → 880 | 32 |
| One atom joined with its raised offset | 250,000 | 46.1 → 46.3 | 112 → 112 | 2 |

[All evaluator samples](samples.csv). To rerun a sample, build
`.x/bench/history/2026_12_15_level_atom_sharing/level_join.exe`
with Dune and call the executable with `dominated 40000`, `distinct 250000`,
or `singleton 250000`.

The [Agda control](level_join.agda) checks dominance and offset replacement.
Agda 2.8.0 and the reference, cached, native, and projection Ag2O evaluators
accept it. All three standard library v2.4 modules give identical output
across both builds. Five fresh-process `ag2o check` pairs per module
alternate their order. The table reports medians from `/usr/bin/time -lp`.

| Module | Checked definitions | Retired instructions, base → candidate | Peak RSS bytes, base → candidate |
| --- | ---: | ---: | ---: |
| `Data.Nat.Base` | 77 | 333,888,425 → 332,622,883 | 24,788,992 → 24,887,296 |
| `Function.Bundles` | 1,021 | 643,559,597 → 641,706,890 | 32,260,096 → 32,243,712 |
| `Algebra.Bundles` | 2,148 | 813,524,883 → 815,268,725 | 36,257,792 → 36,454,400 |

[All standard library samples](stdlib_samples.csv). The instruction count
falls on the first two modules and rises by 0.21% on `Algebra.Bundles`.
