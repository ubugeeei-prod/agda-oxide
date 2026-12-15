# Absurd patterns after a constructor split

[Decision 1459](../../../decisions/1459_absurd_indices.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,353](../2026_12_15_sealed_indices/current.txt)
plus 3 newly verified paths bring the total to **3,356 of 9,424** (35.61%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,303 for v0.9, 3,306 for 2d159b4d and 3,354 for f92da774.

Graded Type Theory reaches **240 of 472**. See the [four modes](modes.tsv)
for individual costs under concurrent load.

| Under Graded/Modality/Extended/K-not-allowed | Definitions |
| --- | ---: |
| Erased-matches.agda | 3,225 |
| No-erased-matches.agda | 3,282 |
| Only-some-erased-matches.agda | 3,258 |

Agda 2.8.0 accepted the new imports using the
[original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
At 3c547e95 each stopped on an undecidable equality after splitting
the first argument of an extended lambda. At 114b7e93 the original
files passed individually with default budgets. Reference, cached,
native and projection modes produced identical output per input.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

## Control

On the same pinned OxCaml toolchain, reference mode on
`Graded/Modality/Morphism/Configuration.agda` with `/usr/bin/time -lp`
gave identical output for 2,288 definitions. The baseline predates
the intervening optional JIT history changes. The reference check
does not opt into those probes.

| Revision | Wall s | User s | Maximum RSS B | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 3c547e95 | 7.71 | 7.41 | 924368896 | 63963802497 |
| 114b7e93 | 6.74 | 6.60 | 924123136 | 63943294444 |
| 114b7e93 | 6.74 | 6.61 | 927776768 | 63856435914 |
| 3c547e95 | 6.71 | 6.57 | 924762112 | 63889212188 |

Mean user time fell 5.51%, retired instructions fell 0.04% and mean
peak RSS rose 0.15%. The first run accounts for the timing difference
under concurrent load. No speedup is claimed.

## Combined verification

At 114b7e93 a fresh [reference replay](replay.tsv) checked the 30
additions since 6c245808 individually. These cover two Cubical modules,
two agda-categories modules, 13 agda-unimath modules and 13 Graded
Type Theory modules. The per-file counts sum to 32,524 definitions,
including repeated dependencies. Use the same include roots as in the
[earlier replay](../2026_12_15_qualified_instances/README.md).
This is a replay of the additions only.
