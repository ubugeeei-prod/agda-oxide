# Local opaque indices in Graded Type Theory

[Decision 1457](../../../decisions/1457_sealed_indices.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,351](../2026_12_15_qualified_instances/current.txt)
plus 2 newly verified paths bring the total to **3,353 of 9,424** (35.58%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,300 for v0.9, 3,303 for 2d159b4d and 3,351 for f92da774.

Graded Type Theory reaches **237 of 472**. Agda 2.8.0 accepted both
imports using the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
At 3c547e95, each file produced identical output separately in reference,
cached, native and projection modes with default budgets.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

| Under Graded/Modality/Extended | Definitions |
| --- | ---: |
| K-allowed.agda | 3,178 |
| K-not-allowed/Only-some-erased-matches/Quotients.agda | 3,265 |

Both previously stopped at the opaque signature of `FA′`. The larger
file used 7,170,883,584 bytes maximum RSS in the reference run.

## Control

Run the same command in reference mode on
`Graded/Modality/Morphism/Configuration.agda` with `/usr/bin/time -lp`.
All runs reported the same 2,288 definitions on Apple silicon with
the pinned OxCaml compiler.

| Revision | Wall s | User s | Maximum RSS B | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e1367a2b | 6.85 | 6.70 | 923811840 | 63926862550 |
| 3c547e95 | 6.66 | 6.53 | 926154752 | 63884343361 |
| 3c547e95 | 6.77 | 6.63 | 923959296 | 63900002987 |
| e1367a2b | 6.81 | 6.66 | 924155904 | 63950187664 |

Mean user time fell 1.5%, peak RSS rose 0.12% on average and retired
instructions fell 0.07%. Concurrent work limits timing precision.
The change addresses completeness.
