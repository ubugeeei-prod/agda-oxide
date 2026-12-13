# Pointwise equalities in the universal property of pushouts

Compared native arm64 macOS builds on OxCaml 5.4.0+ox at `6de9a220`
before and after [decision 1173](../../../decisions/1173_pruned_map_arguments.md).
Each measurement used a new process and the default checking limits.
With `src` pointing to the pinned agda-unimath source directory, run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include "$src" "$file"`.
All files below are in `synthetic-homotopy-theory`.

## Equal results

Both builds checked 66 definitions in `cocones-under-spans.lagda.md`.
The patched binary ran first in the middle pair. The timings vary
more than the instruction counts.

| Measure | Baseline | Patched |
| --- | --- | --- |
| Wall seconds | 1.04, 0.96, 0.99 | 0.98, 0.96, 0.95 |
| User seconds | 0.80, 0.83, 0.82 | 0.80, 0.82, 0.81 |
| Peak RSS bytes | 113541120, 113278976, 113311744 | 113246208, 113164288, 113115136 |
| Retired instructions | 5959202676, 5953372877, 5955198962 | 5955434893, 5954196519, 5952595880 |

## Changed results

The baseline stopped at 349:12 in `universal-property-pushouts.lagda.md`
after 5.87 seconds and 526368768 bytes peak RSS. The patched binary
checked all 46 definitions in 7.29 seconds at 543424512 bytes peak RSS.
It also checked the 55 definitions of `pushouts.lagda.md` in 7.67 seconds
at 574619648 bytes peak RSS. The successful checks do more work.
After formatting, a combined replay passed both modules in 16.55 seconds
at 948862976 bytes peak RSS. A separate run checked 16 definitions in
`dependent-universal-property-pushouts.lagda.md` in 7.27 seconds at
546684928 bytes peak RSS.

Agda 2.8.0 with `--double-check` and ag2o both accepted the reduced
composition example with and without lossy unification. Both rejected
swapping the two maps, supplying a map as the proof and leaving the
inferred pair unused. The native renaming test separately checks an
escaping argument and a self-reference in the reduced result.
