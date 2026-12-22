# Count the importers of open goals in the remaining coverage gap

Seven [accepted roots](../bench/history/2026_12_22_agda_acceptance/files.tsv)
depend on two modules that explicitly allow unsolved metas. Both modules
contain an active interaction hole. Keep all seven roots in both
denominators and give them no coverage credit.

| Project and module | Depends on | First diagnostic in ag2o |
| --- | --- | --- |
| hott_intro/Agda/14-univalence | Own goal at 439:5 | Unsolved goal |
| hott_intro/Agda/15-groups | 14-univalence | Same goal |
| hott_intro/Agda/16-sets | 15-groups | Same goal |
| hott_intro/Agda/group-completion | 15-groups | Same goal |
| agda_calf/src/Calf/Parallel | Own goal at line 61 | Unsupported rewrite pattern at 44:1 |
| agda_calf/src/Examples/Exp2 | Calf.Parallel | Same rewrite pattern |
| agda_calf/src/Examples/TreeSum | Calf.Parallel | Same rewrite pattern |

Use the [pinned revisions](../bench/history/2026_12_23_structure_identity/projects.tsv)
and release build `e2f3ee568`. Run `check --jobs 1 --diagnostics compact`
on each root separately in reference, cached, native and projection
modes. Include `hott_intro/Agda` for the first four roots and both
`agda_calf/src` and `standard_library/src` for the last three.
All 28 processes exited 1 with identical output across modes per root.

The [previous bound](3594_hott_game_remaining.md) already includes
14-univalence. Its three importers and the three Calf roots are six
additional files. Even if every other input passed, closed checks
could cover at most 6,745 of 6,760 additional roots with these pins.
Supporting the rewrite at line 44 would still leave the missing step
of `boundg/par` at line 61. Which later revisions complete the proofs?
