# Separate checked examples from exhausted Graded Type Theory imports

Continue [the longer replays](3735_graded_type_theory_timeouts.md)
in the same export, with the same command, project libraries and
interfaces. Replay the four README roots in table order, keeping the
interfaces built before either heap limit.

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `README/First-class-universe-levels.lagda.md` | 0 | 626.85 | 314.89 | 3956457472 |
| `README/Graded-type-theory.agda` | 251 (heap) | 578.01 | 390.39 | 5718278144 |
| `README/Opaque-definitions.lagda.md` | 0 | 140.22 | 42.33 | 2848882688 |
| `README/Recursion.agda` | 251 (heap) | 448.78 | 249.39 | 5509824512 |

Agda 2.8.0 accepted both literate examples. The two other checks
exhausted the 7 GiB heap while checking imports under Graded.Heap.
Keep those results undetermined. It remains open whether checking
the intermediate modules separately will let both roots finish.

Together with the earlier five successes, seven of the package's 34
timeouts in the [original audit](../bench/history/2026_12_22_agda_acceptance/README.md)
now have upstream acceptance evidence. At the
[0c779b172 snapshot](../bench/history/2026_12_23_type_topology_sharp_elements/README.md)
this splits the 196 remaining paths into 138 accepted and 58
undetermined. Neither result counts as Ag2O coverage on its own.
