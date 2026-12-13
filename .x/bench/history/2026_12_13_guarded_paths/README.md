# Guarded path checks

On Darwin arm64 with the pinned OxCaml development build, alternate
`e7f05afe` and the [guarded path change](../../../decisions/0995_guarded_paths.md).
Run `agx check --include .x/fixtures/git/cubical .x/fixtures/git/cubical/Cubical/Codata/M/MRecord.agda`
in fresh processes under `/usr/bin/time -lp`. Discard one warm-up pair.
Compare stdout byte for byte on each pair. Both versions checked 11
definitions, including the coinductive eta path. Other work ran concurrently.

| Median of [seven pairs](pairs.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.02 | 0.02 |
| User seconds | 0.02 | 0.02 |
| Maximum RSS in bytes | 20,742,144 | 20,725,760 |
| Retired instructions | 188,194,822 | 188,897,343 |

The additional checks cost 0.37% more instructions on this input. The
timer resolution is too coarse to distinguish these runs. Exclude the
newly accepted roots from timing comparisons because their old checks
stopped early.
