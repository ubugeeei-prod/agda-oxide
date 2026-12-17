# Deferred calls

The [previous 485](../2026_12_16_spans_properties/categories.txt) plus
[this module](additions.txt) bring agda-categories to
[**486 of 502**](categories.txt) (96.81%).

[Decision 2308](../../../decisions/2308_folded_readback_trial.md#second-step-deferred-calls)
defers calls of definitions without pattern matching until their value is
needed. `Categories/Diagram/Limit/Ran.agda` exhausted the step budget
before. At `34af1f9d` the four modes checked its 422 definitions within
the default limits.

| Mode | Wall s | Peak RSS KB |
| --- | ---: | ---: |
| reference | 117.99 | 1724184 |
| cached | 116.40 | 1719416 |
| native | 119.19 | 1712832 |
| projection | 107.85 | 1637776 |

The four checks ran concurrently on a 32-vCPU Blacksmith Testbox. The same
build checked all 485 previously recorded modules, 12 at a time. The
previous Agda 2.8.0 runs accepted the original file.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

The other 16 failures remain. `Diagram/Colimit/Lan`, which imports Ran,
still exhausts the step budget. `Bicategory/Instance/EnrichedCats` and
`Pseudofunctor/Instance/EnrichedUnderlying` now stop on a mismatch at
`EnrichedCats.agda:63:41` instead of exhausting the budget.

## Correction

`c4981dfb` keeps projection copies eager because deferring them broke four
agda-unimath integer modules through stale kept reducts. With that change
`Categories/Diagram/Limit/Ran.agda` exhausts the step budget again, so
agda-categories is back at
[485 of 502](../2026_12_16_spans_properties/categories.txt) until kept
reducts are valid across forks and definition changes.
