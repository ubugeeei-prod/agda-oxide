# Pruning at a fresh function argument

[Decision 2229](../../../decisions/2229_pruning_images.md) · [Source](../../../../agda-oxide/semantics/core/unify/unify_variance.ml)

Compare release builds on 5040581c0 with OxCaml 5.4.0+ox on a shared
Apple M5 Pro. Use the `MapImage` case in the
[specification](../../../../agda-oxide/semantics/core/unify/unify_metavariables.agda)
in a module with just the Nat and Equality imports. Add a parameter
`u` before `n` to the last proof and replace both endpoints' final
argument `block n (f n)` with `block u (f u)`. This lets the baseline
drop the argument by the absence of `u`. Repeat that equality 256 times
under distinct names. Agda 2.8.0 double-checked the resulting module.

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
either one such module or eight differently named copies in one process.
Alternate process order across eight pairs per comparison. Every pair
had identical stdout and 261 checked definitions per input.

| Input and strategy | Mean wall (s) | Mean user (s) | Mean peak RSS (bytes) | Mean instructions |
| --- | ---: | ---: | ---: | ---: |
| [One, eager](cost.csv) | 0.03125 → 0.02500 | 0.010 → 0.010 | 26,820,608 → 26,789,888 | −0.57% |
| [Eight, eager](larger.csv) | 0.16375 → 0.16750 | 0.13125 → 0.13500 | 36,544,512 → 36,200,448 | +2.59% |
| [Eight, fallback](alt.csv) | 0.21500 → 0.19875 | 0.14625 → 0.15625 | 36,579,328 → 37,068,800 | +1.89% |

`before2` is the baseline. The initial `trial` opened the map before
trying ordinary pruning. The retained `alternate` retries only if that
pruning leaves the original hole unsolved. On a single equality the
first successful budget went from 894 to 920 steps in the eager version
and 911 with the fallback. The extra inference has a cost. The fallback
wall mean includes a 0.44 s baseline outlier and does not establish a
speedup.

The previously rejected example with `n` in place of `u` accepts at 931
steps and exhausts its budget at 930 in every mode. The full package
input formerly failed, so its successful runs measure coverage only.

[All four evaluators](samples.tsv) accepted the unmodified extraction
properties at graded-type-theory `fbe73619` with standard library
`2a5a0dec`, one job, default budgets and explicit package and stdlib
source roots. The pinned Agda 2.8.0 check also passed with the
project's library file.
