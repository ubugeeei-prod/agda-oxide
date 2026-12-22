# Keep accepted files with open goals in the coverage target

The [Agda acceptance audit](../bench/history/2026_12_22_agda_acceptance/files.tsv)
marks all five files below as accepted. They explicitly request
`--allow-unsolved-metas`. Each has a source hole where the release checker
at `0d71efa48` reports an unsolved goal. These locations are in active
code. Counting textual occurrences of `{!!}` would include comments,
for example at line 269 of `14-univalence.agda`.

| Pinned file | First unsolved goal reported by ag2o |
| --- | ---: |
| cs410_17/exercises/Ex1.agda | 49:12 |
| club/lectures/reduction/exercises/NewmansLemma.agda | 53:24 |
| hott_intro/Agda/14-univalence.agda | 439:5 |
| agda_unimath/src/type-theories/simple-type-theories.lagda.md | 212:45 |
| agda_unimath/src/type-theories/unityped-type-theories.lagda.md | 377:7 |

Run each root separately with the manifest include paths, one job,
compact diagnostics and default limits. All 20 release checks exited 1.
For each input the reference, cached, native and projection evaluators
agreed byte for byte on stdout and stderr.

Fresh Agda 2.8.0 exports reproduced exit zero for Ex1 with the
[three include roots](3567_cs410_17_remaining.md) and for NewmansLemma
with its containing directory as the source root. Both used
`--no-libraries`. The exit status alone cannot certify closed terms.

Keep [3579](3579_agda_accepted_coverage.md) and the
[closed-solution checks](../../agda-oxide/semantics/elab/constraints/metas_inferred_levels_test.ml)
together. Do not drop these inputs or count them as successes. With
these pins and the [current denominator](../bench/history/2026_12_22_schmitty_explicit_roots/README.md),
these five alone bound the additional projects at 6,755 of 6,760.
Should a future inventory distinguish exercises with intentional holes
from completed developments?
