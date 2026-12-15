# Generalized indices and reflected domains

[Decision 1465](../../../decisions/1465_record_indices_and_reflection.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,367](../2026_12_15_overloaded_scrutinees/current.txt)
plus 11 newly verified paths bring the total to **3,378 of 9,424** (35.84%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,325 for v0.9, 3,328 for 2d159b4d and 3,376 for f92da774.

Graded Type Theory reaches **260 of 472** and agda-unimath reaches
**1,928 checked files**. Each of the 11 additions passed independently
in all four evaluator modes.

## Reproduction

Agda 2.8.0 accepted the original modules. Use the
[original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources)
for Graded Type Theory. In Ag2O use one fresh process per file
and mode (reference, cached, native and projection) and leave the
work limits unchanged.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$GRADED_FILE"
src=.x/fixtures/git/agda_unimath/src
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include "$src" "$src/reflection/type-checking-monad.lagda.md"
```

The [downstream runs](modes.tsv) at bd02f6f1 build on the
[ten modules](../2026_12_15_overloaded_scrutinees/README.md) from the
previous inventory. Definition/Typed/Decidable/Internal/Context.agda
passed separately with 927 definitions in all four modes at 812aa542
(integrated as ddb4396d) and reference mode at ef267a9c.
The agda-unimath type-checking monad module reported 62 definitions
in all four modes at ef267a9c. Graded/Derived/Nat.agda and
Graded/Usage/Properties/Zero-one.agda remain excluded.

## Controls

Use `/usr/bin/time -lp` with the reference command on the pinned
OxCaml toolchain. Internal/Term.agda under Definition/Typed/Decidable
checked 849 definitions with identical output in each run.

| Revision | Elapsed s | User s | Peak RSS MB | Retired instructions G |
| --- | ---: | ---: | ---: | ---: |
| 5d2de467 | 11.39 | 5.05 | 601.37 | 37.732 |
| 812aa542 | 13.97 | 5.18 | 604.05 | 37.706 |
| 812aa542 | 14.79 | 5.10 | 603.49 | 37.739 |
| 5d2de467 | 13.37 | 4.88 | 601.36 | 37.868 |

The record-index fix used 3.5% more user time and 0.4% more memory
on average, with 0.2% fewer instructions under concurrent load.
For reflected inference, 100 modules each running bindTC on inferType
of a parameter and ignoring the result checked 103 definitions.
Preserving written domains increased mean retired instructions by 2.8%.

| Revision | Elapsed s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| d613c888 | 0.02 | 20070400 | 127193160 |
| ea338b17 | 0.02 | 20135936 | 130493699 |
| ea338b17 | 0.03 | 20152320 | 131226372 |
| d613c888 | 0.01 | 20054016 | 127498279 |

A separate seven-definition quotation control importing builtin
Reflection kept identical output across the signature checks. In the
order 685cbe6e, d613c888, d613c888, 685cbe6e, retired instructions
were 82288827, 82333294, 82584489 and 81932988. Both workloads are
too short to draw conclusions from elapsed times.
