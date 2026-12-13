# Synonyms in local record patterns

[Decision 1176](../../../decisions/1176_let_pattern_synonyms.md)
changes how the elaborator groups local declarations. Compared
`11c9afdb` against the change on macOS arm64 with OxCaml 5.4.0+ox.
Each sample started a fresh process under concurrent development load.
For each pinned agda-unimath source file, use its original library
options and the default checking limits.

```
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include "$src" "$file"
```

## Original files

The baseline reported a missing signature for `_,_` at 576:17 in
`set-theory.countable-sets`, also reached from
`elementary-number-theory.addition-integers`. In
`foundation.types-with-decidable-dependent-pair-types` the first
component was out of scope at 354:66. The final build checked each
file unmodified. These runs have different outcomes.

| Module | Definitions | Baseline seconds | Patched seconds | Baseline RSS bytes | Patched RSS bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| countable-sets | 80 | 19.74 | 21.89 | 2126856192 | 2119876608 |
| addition-integers | 49 | 27.57 | 20.29 | 2028584960 | 2028552192 |
| types-with-decidable-dependent-pair-types | 76 | 18.77 | 25.30 | 2031976448 | 2036596736 |

## Equal results

In a separate copy of the last file, replace `(x , H)` on line 353
with `(pair x H)`. Both builds checked all 76 definitions, using
the same dependencies as the original. Samples are grouped by build.

| Measure | Baseline | Patched |
| --- | --- | --- |
| Wall seconds | 20.88, 26.33, 21.19 | 25.41, 21.73, 20.41 |
| User seconds | 19.77, 21.88, 20.30 | 21.26, 20.33, 19.52 |
| Peak RSS bytes | 2025422848, 2027077632, 2024947712 | 2048425984, 2049130496, 2050867200 |
| Retired instructions | 184804276974, 184888922352, 184794700713 | 184805242739, 184703575385, 184680599746 |

Median wall time grew from 21.19 to 21.73 seconds, within run-to-run
variation. Median peak RSS grew by about 24 MB. The median retired
instruction counts differ by less than 0.1%.

## Checking the boundary

Agda 2.8.0 with `--double-check` and the final candidate agreed on
seven positive and nine negative controls. They include consecutive
and dependent patterns, a reordered synonym and bare names shadowing
synonyms. Both rejected a wrong result, repeated variables, refutable
or non-eta patterns, missing arguments, an irrelevant value used
relevantly and a binding in a where block. In a negative example with
a function argument shadowing a synonym, Agda reported a scope error
and ag2o reported a missing synonym argument.

Both also checked the updated `binders.agda` witness. The four
native suites for binders, definitions, patterns and synonyms passed
88 named cases including two differential cases.

## Package coverage

The [direct checks](additions.tsv) add 3 original files to the
[previous inventory](../2026_12_14_library_more_dependencies/current.txt).
The [combined list](current.txt) covers 2,105 of 9,424 files (22.34%)
across the 47 additional projects, including 1,228 of 3,071 in agda-unimath.
