# Class levels in TypeTopology

[Decision 2108](../../../decisions/2108_bound_instance_levels.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,531](../2026_12_16_graded_downstream/README.md)
plus 29 newly verified paths bring the total to **3,560 of 9,424** (37.78%).

TypeTopology reaches **484 of 1,035**. Categories.Pre and
MonadOnTypes.NonEmptyList previously reported missing instances.
The change in `79281d67` enabled their checks and the downstream
checks below. Categories here is a TypeTopology directory. The separate
agda-categories package count is unchanged.

## Reproduction

Use the pinned TypeTopology checkout at `db9692d2`. Run each
original file in its own process with the default limits. Agda
2.8.0 accepted each source in a separate copy of the project.

```sh
agda --no-default-libraries "source/$file.lagda"
ag2o check --jobs 1 --diagnostics compact --eval-mode "$mode" \
  --include source "source/$file.lagda"
```

All four modes agreed on each compact report. Elapsed seconds include
imports and concurrent checks. Aggregate roots with zero definitions
still require every import to check.

| File under source, without .lagda | Definitions | Reference | Cached | Native | Projection |
| --- | ---: | ---: | ---: | ---: | ---: |
| Categories/Displayed/Examples/Magma | 23 | 0.84 | 0.82 | 0.86 | 0.83 |
| Categories/Displayed/Examples/index | 0 | 0.84 | 0.82 | 0.82 | 0.83 |
| Categories/Displayed/Functor | 40 | 0.22 | 0.22 | 0.22 | 0.22 |
| Categories/Displayed/Notation/Pre | 74 | 0.21 | 0.20 | 0.20 | 0.20 |
| Categories/Displayed/Notation/Univalent | 6 | 0.54 | 0.53 | 0.53 | 0.53 |
| Categories/Displayed/Notation/index | 0 | 0.54 | 0.53 | 0.52 | 0.53 |
| Categories/Displayed/Pre | 43 | 0.19 | 0.18 | 0.18 | 0.19 |
| Categories/Displayed/Total | 76 | 0.75 | 0.75 | 0.75 | 0.75 |
| Categories/Displayed/Univalent | 18 | 1.16 | 0.53 | 0.52 | 0.56 |
| Categories/Displayed/index | 0 | 0.98 | 0.84 | 0.82 | 0.84 |
| Categories/Examples/Set | 24 | 0.53 | 0.52 | 0.51 | 0.54 |
| Categories/Functor | 27 | 0.17 | 0.16 | 0.16 | 0.16 |
| Categories/Notation/Functor | 48 | 0.16 | 0.16 | 0.16 | 0.16 |
| Categories/Notation/Pre | 18 | 0.17 | 0.16 | 0.15 | 0.16 |
| Categories/Notation/Univalent | 5 | 0.48 | 0.47 | 0.50 | 0.47 |
| Categories/Pre | 22 | 0.16 | 0.15 | 0.15 | 0.16 |
| Categories/Univalent | 23 | 0.48 | 0.47 | 0.47 | 0.47 |
| Games/AllOptimalPlays | 223 | 3.39 | 3.34 | 3.37 | 3.41 |
| Games/AlphaBeta/Article | 176 | 2.42 | 2.39 | 2.42 | 2.47 |
| Games/AlphaBeta/Examples | 130 | 2.07 | 2.08 | 2.11 | 2.36 |
| Games/AlphaBeta/Maximizer | 117 | 1.60 | 1.59 | 1.62 | 1.85 |
| Games/AlphaBeta/Minimizer | 87 | 1.60 | 1.59 | 1.62 | 1.61 |
| Games/AlphaBeta/OptimalPlays | 521 | 1.63 | 1.63 | 1.65 | 1.67 |
| Games/AlphaBeta/Player | 4 | 1.54 | 1.56 | 1.56 | 1.56 |
| Games/AlphaBeta/Summary | 208 | 1.64 | 1.65 | 1.69 | 1.67 |
| Games/AlphaBeta/ViaProductsOfQuantifiers | 199 | 1.60 | 1.62 | 1.65 | 1.87 |
| Games/AlphaBeta/index | 0 | 2.41 | 2.41 | 2.41 | 2.74 |
| MonadOnTypes/NonEmptyList | 61 | 1.55 | 1.54 | 1.53 | 1.54 |
| MonadOnTypes/index | 0 | 1.57 | 1.57 | 1.59 | 1.60 |

Agda with `--double-check` and all four modes agreed on the reduced
generalized signature, an instance requiring equal levels, two
competing witnesses and an incorrect result. The focused suite
passed 101 cases. Functor-Composition still fails at 47:26.

## Equal-output checks

Use the pinned OxCaml development profile on macOS arm64. Compare
A (`60dfd21a`) with B (the same sources plus the instance change)
using `/usr/bin/time -lp` in reference mode. Categories.Notation.Wild
checked 69 definitions. For standard-library-classes.agda, add
`--safe` and use the two include paths in the
[stdlib-classes replay](../2026_12_16_instance_indices/README.md).
Both builds checked the umbrella and its imports with identical output.

| Control | Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Wild | A | 0.02 | 0.02 | 22380544 | 180797048 |
| Wild | B | 0.02 | 0.02 | 22380544 | 180605542 |
| Wild | B | 0.02 | 0.02 | 22429696 | 181512441 |
| Wild | A | 0.02 | 0.02 | 22396928 | 181279419 |
| Classes | A | 5.22 | 5.08 | 326844416 | 45518886483 |
| Classes | B | 5.22 | 5.12 | 327909376 | 45439853856 |
| Classes | B | 5.22 | 5.12 | 327729152 | 45482608255 |
| Classes | A | 5.44 | 5.13 | 326811648 | 45505835647 |

The Wild control is at timer resolution. Mean instructions rose
0.01% there and fell 0.11% on Classes. On Classes elapsed time fell
2.06%, user time rose 0.29% and peak RSS rose 0.30%. These measurements
do not establish a speedup.
