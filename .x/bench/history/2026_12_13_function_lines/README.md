# Infer the edges of a square of functions

Combine [730 preceding paths](../2026_12_13_fast_comparisons/checked.txt)
with these four upstream originals at Cubical f92da774 for at least
734 of 1,257 (58.39%). No annotations were added to the library.

| Path | Definitions |
| --- | ---: |
| Cubical/Categories/Instances/Free/Functor.agda | 76 |
| Cubical/Tactics/FunctorSolver/Solver.agda | 50 |
| Cubical/Tactics/FunctorSolver/Reflection.agda | 6 |
| Cubical/Categories/Instances/Slice/Functor.agda | 105 |

Run `ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.
A module importing these four files also passed in reference, native,
projection and cached modes. FunctorSolver.Examples still stops at
the unsupported reflection operation `withReduceDefs`.

Agda 2.8.0 accepted the originals and a single importer for all 734
files. Follow the [importer procedure](../2026_12_13_fast_comparisons/README.md#replay)
with the combined paths sorted, using Checked537 as the module and
file stem. SHA-256 was
`063f7ecaaedc13cd2fb44d4307e875ed9e5e133ab6de4d716ac9be26e8c359de`.

## Cost on forward paths

Use the [reversed line test](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml)
with `f ≡ g` in each placeholder and `q i x` in the argument of D.
Repeat the inner module with names Control0 through Control255.
Build with the pinned OxCaml compiler on Apple Silicon and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Demo.agda`.
Warm both binaries once and alternate order for [eight pairs](pairs.csv).
Each process returned identical output for 1,024 definitions. The
medians differ by less than 0.3% in instructions and peak RSS.
Other checks ran concurrently.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 8726ce5e | 0.05 | 0.03 | 24,313,856 | 357,261,021 |
| [Infer before eta](../../../decisions/1129_function_lines.md) | 0.05 | 0.03 | 24,281,088 | 356,334,125.5 |
