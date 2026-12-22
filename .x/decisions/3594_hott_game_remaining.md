# Account for the remaining HoTT Game exercises and imports

The [inventory](../bench/history/2026_12_22_schmitty_explicit_roots/projects.tsv)
covers 11 of the 32 files at `216c83ec24a9`. All 21 other roots appear
as accepted in the [Agda audit](../bench/history/2026_12_22_agda_acceptance/files.tsv).
Check those rows individually with release `9c4260d1e`, the manifest
roots for The HoTT Game and Cubical, compact diagnostics, one job and
default limits. All 84 processes exited 1. Reference, cached, native
and projection runs produced identical diagnostics for each input.

The library descriptor `TheHoTTGame.agda-lib` enables
`--allow-unsolved-metas`. Four roots reach an explicit `{!!}` in the
first chapter, `0Trinitarianism`. Keep them alongside the
[other accepted exercises with open goals](3591_accepted_open_goals.md).

| Root | First open goal | Definition |
| --- | ---: | --- |
| Quest0.agda | 8:14 | TrueToTrue |
| Quest1.agda | 6:12 | isEven |
| Quest2.agda | 6:12 | isEven |
| Quest3.agda | 6:9 | `_+_` |

All 68 other runs stop at the same imported edge in
`Cubical/Foundations/Equiv/Properties.agda` at 195:74. The path begins
at `f (s .fst (f x))` where the written corner demands `f x`.
The [local double-check and upstream correction](0705_square_endpoint_oracle.md)
explain why preserving this endpoint matters. A corrected dependency
would require replaying all 17 roots to discover any later failures.

Keep all 21 in both denominators. Even the nine explicit open goals
across the two records limit closed checks to 6,751 of 6,760 in the
current additional-project target. Should a future pin update track
the corrected Cubical dependency separately from these exercises?
