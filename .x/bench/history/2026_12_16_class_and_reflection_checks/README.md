# Complete stdlib-classes and check reflection and dyadic modules

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,505](../2026_12_15_measurable_ledger/README.md)
plus 13 newly verified paths bring the total to **3,518 of 9,424** (37.33%).

## stdlib-classes

The [instance trial fix](../2026_12_16_instance_indices/README.md)
brings stdlib-classes to **98/98**. In separate copies of the pinned
sources Agda 2.8.0 checked the umbrella and its Class.Null import
with `--no-libraries --safe -i CLASSES -i STDLIB/src`. Agda reported
warnings and exited successfully. Ag2O checked both roots separately.

## agda-unimath and TypeTopology

Each original root below passed all four evaluation modes with the
default limits. From each pinned project directory use
`agda --no-default-libraries DIR/FILE` with Agda 2.8.0 and
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include DIR DIR/FILE`.
Use src for agda-unimath `6ccc9c78` and source for TypeTopology
`db9692d2`. The zero counts are aggregate modules with checked imports.

| Root | Definitions | Ag2O revision |
| --- | ---: | --- |
| reflection/precategory-solver.lagda.md | 20 | f7dc8625 |
| reflection.lagda.md | 0 | f7dc8625 |
| foundation/coherently-invertible-maps.lagda.md | 4 | 2406f18d |
| Rationals/Type.lagda | 132 | 7250f5f9 |
| Rationals/Addition.lagda | 45 | 7250f5f9 |
| Dyadics/Type.lagda | 192 | 7250f5f9 |
| Dyadics/Negation.lagda | 15 | 7250f5f9 |
| Dyadics/Multiplication.lagda | 63 | 7250f5f9 |
| Dyadics/Order.lagda | 27 | 7250f5f9 |
| Dyadics/Addition.lagda | 104 | 7250f5f9 |
| Dyadics/index.lagda | 0 | 7250f5f9 |

The reflection checks used the patch integrated as `f7dc8625` on top
of the two earlier reflection fixes. The last agda-unimath root
already passed before these changes. The eight TypeTopology checks
also document existing behavior, bringing that project to 449/1,035.
The Rationals.Multiplication run reached an external memory guard
and contributes no path.
