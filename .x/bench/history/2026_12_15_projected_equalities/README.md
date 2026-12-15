# Monoidal relations in agda-categories

[Decision 1405](../../../decisions/1405_projected_equalities.md) adds
`Categories/Category/Monoidal/Instance/Rels.agda` to the
[previous 460 paths](../2026_12_15_pointwise_law/categories.txt).
The [cumulative inventory](categories.txt) reaches **461 of 502 files (91.83%)**.
The combined build also checked Posets and Rels together (203 definitions).
The other 459 paths are inherited. No module in the checkout imports
this file.

Use agda-categories `02be9337` and standard library `2a5a0dec`
with OxCaml 5.4.0+ox on Apple Silicon. The earlier checker (SHA-256 prefix `7d71956e8e3a`)
stops at 110:20. Writing `monoidalHelper (Rels o ℓ)` in a copy
instead of `monoidalHelper _` gets to 141:47, where the checker
cannot refine a pair of projected indices. The changed planner and
two-field eta split check the unmodified source in all four modes.
[Agda 2.8.0 also checked the fixture](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check).

```sh
c=.x/fixtures/git/agda_categories/src
s=.x/fixtures/git/standard_library/src
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$c" --include "$s" "$c/Categories/Category/Monoidal/Instance/Rels.agda"
```

Each sample uses a fresh process and default checker budgets. A monitor
polled RSS every 200 ms. No memory or wall-time guard fired.

| Evaluator | Definitions | Wall seconds | Largest RSS sample in KiB |
| --- | ---: | ---: | ---: |
| reference | 75 | 20.728 | 3611408 |
| cached | 75 | 22.155 | 3606768 |
| native | 75 | 21.893 | 3599840 |
| projection | 75 | 22.793 | 3655888 |

## Equal-output control

Use the first 86 lines in a separate file named `rels_prefix.agda`
with module name `_`. This covers the cartesian and cocartesian
structures before the monoidal declaration. In reference mode both
binaries report 22 definitions and identical output. The baseline
(SHA-256 prefix `8d95c0be01c6`) took 21.502 s with 3643216 KiB sampled RSS. The changed build (`ae1780014300`) took
22.704 s with 3633968 KiB sampled RSS. A single pair on a shared host does not establish a speed
difference.

## Differential checks

Run the [record argument](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml),
[projected equality](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
and [cross-field](../../../../agda-oxide/semantics/elab/constraints/indices_test.ml)
examples as standalone modules with `agda --no-libraries --double-check`
and each evaluator. Agda 2.8.0 and all modes agree on thirteen cases.
They accept the record field, both orientations of the associator and
the reversed field equation. Nine negative cases cover the wrong field
type, missing pattern coverage, a proof hole, two uses of repeated
reflexivity under `--without-K`, an unrelated target and three
restrictions on record refinement. The earlier checker accepted only the
reversed field equation.
