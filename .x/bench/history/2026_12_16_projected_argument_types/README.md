# Projected argument types in Equality

[Decision 2214](../../../decisions/2214_projected_argument_types.md) · [Original paths](candidates.txt)

The full `Equality.agda` previously stopped at `T-irr` on line 2211.
Reference mode now checks 401 definitions. The 11 listed originals
also passed Agda 2.8.0. From an isolated copy of the pinned equality
fixture use `--no-libraries --no-import-sorts --erasure
--hidden-argument-puns --warning=noUnsupportedIndexedMatch -i src`.
For Ag2O use `check --jobs 1 --eval-mode reference --diagnostics compact`
and include only the fixture's `src` directory. The path list records
reference discovery for separate four-mode verification.

## Equivalent control

Copy the same fixture privately and end `src/Equality.agda` after line
2186, the last complete proof before `cong-respects-relevant-equality`.
Keep its project options and imports. Compare the reference check under
`/usr/bin/time -lp` on macOS arm64 using the pinned development compiler.
A is f9712b79 with the shared-scope pruning change from 0ca92589.
B also recovers projected argument types. All eight outputs matched
byte for byte, including the same count of 396 definitions.

Median elapsed time moved from 1.28 to 1.26 s and user time from
1.25 to 1.235 s. Median peak RSS fell 0.06% and median instructions
rose 0.004%. The first elapsed sample was unusually high. This
control does not demonstrate a reliable speedup.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 2.02 | 1.25 | 137347072 | 14527680199 |
| B | 1.23 | 1.21 | 135954432 | 14466681494 |
| B | 1.26 | 1.23 | 135987200 | 14471317877 |
| A | 1.28 | 1.25 | 135905280 | 14469137083 |
| B | 1.26 | 1.24 | 137199616 | 14473010255 |
| A | 1.27 | 1.24 | 136200192 | 14466986692 |
| A | 1.28 | 1.26 | 135970816 | 14467707491 |
| B | 1.28 | 1.26 | 136019968 | 14466660921 |
