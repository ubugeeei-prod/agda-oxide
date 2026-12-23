# Resolve the remaining upstream Graded Type Theory timeouts

Continue the [compaction runs](3756_graded_heap_compaction.md)
with the same heap limit, library file and dependency interfaces.
Run these last four roots separately, in order. The Definable check
also built Has-box-cong.Equivalent.For-level, where the earlier
Everything process stopped. The Recursion check built
Heap.Soundness.Counterexample.

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `Graded/Has-box-cong/Definable.agda` | 0 | 359.36 | 245.36 | 5508530176 |
| `README/Graded-type-theory.agda` | 0 | 90.35 | 54.98 | 2804203520 |
| `README/Recursion.agda` | 0 | 94.00 | 60.06 | 3104194560 |
| `Everything.agda` | 0 | 196.93 | 135.71 | 4051419136 |

The exports again matched both [pinned repositories](3735_graded_type_theory_timeouts.md)
excluding Git metadata and build output. Agda 2.8.0-3d04bac has
now accepted each of the 34 roots that timed out in this project.
This is evidence from multiple runs with shared interfaces. How
much memory a single cold Everything run needs remains open.

Of the 189 outstanding roots in the [47 additional projects](../bench/history/2026_12_23_unimath_metric_spaces_index/README.md),
the original audit accepts 125. The [literature replay](3750_unimath_literature_timeouts.md)
adds one outstanding acceptance and these Graded runs add 34.
That leaves 160 accepted and 29 undetermined. The latter comprise
24 in Abstract Binding Trees, two in aopa, and one each in
hott_intro_agda, ial and licata_hott. Keep all 189 in the Ag2O
target until they pass its checks.
