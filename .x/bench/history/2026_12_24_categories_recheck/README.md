# Recheck every recorded agda-categories module

A fresh check of all 501 recorded modules at `54b159044` accepts
[**492 of 502**](categories.txt) (98.01%). The earlier 501 was a cumulative
count: each update added new modules without rechecking the older ones.

[Nine modules](regressions.txt) now exhaust the default budget of 100 million
steps. They stop at four places.

| Module | Position | Recorded modules that stop there |
| --- | --- | ---: |
| `Category/Construction/EnrichedFunctors` | 16:1 | 5 |
| `Diagram/Limit/Ran` | 297:57 | 2 |
| `Bicategory/Construction/Spans/Properties` | 30:5 | 1 |
| `Adjoint/Monadic/Crude` | 106:47 | 1 |

All four already stopped at `6f223e392`. `Ran` passed in
[an earlier check](../2026_12_21_closed_record_dependencies/README.md), so it
regressed in between. The commit is not known yet.
`Diagram/End/Fubini` has never passed.

Each module ran in its own process on a 32-vCPU testbox, 22 at a time, in the
default evaluation mode:

```sh
OCAMLRUNPARAM=b,o=25 ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

The pinned projects together change from 8,555 to 8,546 of 12,343 (69.24%).
The counts of the other projects are still cumulative and were not rechecked here.
