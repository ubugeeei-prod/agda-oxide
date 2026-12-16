# Bound erased inputs

[Decision 2216](../../../decisions/2216_bound_erased_inputs.md)

Agda 2.8.0 accepted the pinned Equality `src/Bijection.agda` in an
isolated fixture with `--no-libraries --no-import-sorts --erasure
--hidden-argument-puns --warning=noUnsupportedIndexedMatch -i src`.
With the explicit `@ω` binder parser change as well, Ag2O checked all
333 definitions in reference, cached, native and projection modes.
Include only the fixture's `src` directory. An early diagnostic probe
that omitted the two annotations is excluded from coverage.

## Equivalent control

Use `/usr/bin/time -lp` with the pinned development compiler on macOS
arm64 for `check --jobs 1 --diagnostics compact --eval-mode reference`
on the original `Equality.agda`. A includes the
[projected argument fix](../2026_12_16_projected_argument_types/README.md).
B adds only the inferred codomain check. All eight runs returned
byte-identical checked output for 401 definitions.

Median elapsed time rose from 1.27 to 1.28 s. Median user time rose
from 1.25 to 1.255 s, median peak RSS rose 0.05% and median retired
instructions fell 0.005%. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 1.43 | 1.38 | 136019968 | 14497761086 |
| B | 1.35 | 1.32 | 136167424 | 14498048774 |
| B | 1.27 | 1.25 | 136151040 | 14495062092 |
| A | 1.26 | 1.24 | 135970816 | 14505264869 |
| B | 1.28 | 1.25 | 135856128 | 14496013670 |
| A | 1.27 | 1.25 | 135905280 | 14493666364 |
| A | 1.27 | 1.25 | 135790592 | 14495499814 |
| B | 1.28 | 1.26 | 135643136 | 14495793140 |
