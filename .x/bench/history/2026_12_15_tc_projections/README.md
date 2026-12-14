# Reflected proper projections and path solvers

Compare 32a613bd with [decision 1404](../../../decisions/1404_tc_projections.md)
using OxCaml 5.4.0+ox on Darwin arm64.

Run `ag2o check --jobs 1 --diagnostics compact` with the Cubical include
root and one module per process. At baseline the category examples
stopped at 24:7 on restricted definition reduction. The new build
checked both original modules at default limits.

| Module | Reference | Cached | Native | Projection |
| --- | ---: | ---: | ---: | ---: |
| Cubical.Tactics.CategorySolver.Examples | 17 | 17 | 17 | 17 |
| Cubical.Tactics.FunctorSolver.Examples | 3 | 3 | 3 | 3 |

Counts are checked definitions. The new executable SHA-256 was
`2e63a8938ed52a346e7bf0d1ea3380b3ccec9d50287399a5791f7c81f1b9a286`.

Agda 2.8.0 with `--safe --double-check` and all four evaluators
checked the colocated proof file and agreed on fourteen reduced
controls. Projection of a constructor returned seven directly,
through a named record and through a named field application.
Requesting another name or numeral failed. The path macro solved
`Box.value (box 7) ≡ 7` and failed for a different endpoint or a
projection used as the proof. Unifying a term containing `g (f _)`
with a domain blocked on `P _` failed inside `noConstraints`.
Replacing the unknown with true succeeded. The native suite passed
56 metaprogram cases and one reflection differential case.

## Package coverage

The [two examples](additions.txt) extend the
[previous 813](../2026_12_15_curried_transport/checked.txt) to
[815 of 1,257 files](checked.txt) (64.84%) in
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
Agda 2.8.0 accepted both with the library flags. The combined build
also checked them in the same process as Currying and OrderedPair,
with 76 definitions across these four original files.

## Existing dispatch cost

Reuse the [earlier control](../2026_12_14_tc_reduction/README.md)
with the macro body
`supply h = withReduceDefs (false , []) (inspect (false , []) h)`.
Run `/usr/bin/time -lp ag2o check --safe --jobs 1` with twelve
occurrences of the same path. All outputs matched byte for byte,
254 definitions per input and 3,000 macro calls per process.
[Samples](samples.csv) record execution order. Pair zero warms both
executables. Nine measured pairs alternate order.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.35 | 0.36 |
| User seconds | 0.22 | 0.22 |
| System seconds | 0.10 | 0.11 |
| Maximum RSS bytes | 23,724,032 | 24,035,328 |

Wall and system times rose by one reporting interval. Maximum RSS
rose by 311,296 bytes. The newly accepted solver examples do not have
an equal-output baseline.
