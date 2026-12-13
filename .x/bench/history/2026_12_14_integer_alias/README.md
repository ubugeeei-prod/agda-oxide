# Library checks and integer synonyms

The [previous 1,402](../2026_12_14_library_frontier/current.txt) plus
[28 distinct additions](additions.tsv) give [1,430 of 9,424](current.txt)
across the 47 additional projects (15.17%). The cumulative lower
bound adds 18 agda-unimath modules, nine TypeTopology modules and
one standard-library-meta module. Every new entry returned success
on its own with imports and the default limits.

Reproduce the [previous search](../2026_12_14_library_frontier/README.md)
with one input per command and the pinned manifest includes.
The 27 rows marked `old` used ag2o677. The remaining row used
`after`, built on f1f5fbf2 with the [INTEGER change](../../../decisions/1161_integer_alias.md)
and SHA-256 `616b924e10724e7caf4ac5ca873a3ecffca08a9a1a7db87d519948becd13e662`.

## Integer checks

From the root of agda-unimath, use these commands.

```sh
ag2o check --jobs 1 --diagnostics compact --include src src/elementary-number-theory/integers.lagda.md
agda --double-check --no-default-libraries -i src src/elementary-number-theory/integers.lagda.md
```

The first command previously rejected the builtin at 50:1 and
now checks 43 definitions in 0.98 s (0.95 s user, 150,274,048 bytes
peak RSS). Agda 2.8.0 accepted the same original with cached
dependencies. The nested sum example and nine negative probes agreed
with `--double-check`. The two remaining differences on additional
positive probes are described in the decision.

Addition of integers, positive rationals, addition of positive
rationals and inequality of rationals now stop in
`category-theory/composition-operations-on-binary-families-of-sets.lagda.md`
at 206:15. None counts as a pass.

## Equal-output control

Save [the direct representation](direct.agda.txt) as `Direct.agda`.
Run `ag2o check --eval-mode reference --jobs 1 --diagnostics compact`
with that path repeated 96 times per process. All 96 summaries
(11 definitions each) were byte-identical. With OxCaml 5.4.0+ox
on Apple Silicon, use `/usr/bin/time -l`, one warmup pair and
[eight alternating pairs](pairs.csv). The two development builds
also differ in unrelated evaluator work.

| Build | Median wall s | Median user s | Median peak RSS bytes | Median instructions |
| --- | ---: | ---: | ---: | ---: |
| old | 0.205 | 0.040 | 17,989,632 | 1,273,544,759.5 |
| after | 0.205 | 0.040 | 17,973,248 | 1,274,416,424 |

Median retired instructions rose by 0.068%, peak RSS fell by
16 KiB and the elapsed time medians were equal under concurrent load.
