# Overloaded synonyms and with-expressions

[Decision 1463](../../../decisions/1463_overloaded_scrutinees.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,357](../2026_12_15_quoted_patterns/current.txt)
plus 10 newly verified paths bring the total to **3,367 of 9,424** (35.73%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,314 for v0.9, 3,317 for 2d159b4d and 3,365 for f92da774.

Graded Type Theory reaches **250 of 472**. Agda 2.8.0 accepted
the ten original imports using the
[original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Run one input per process on the pinned fixtures, under default
budgets, for reference, cached, native and projection.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

Under Definition/Typed/Properties, Definition.agda reached 1,722
definitions and Transparentisation.agda reached 995 in each mode
with d4dd47e0 and 5d2de467 (integrated as 2b10c5b0 and f90126e0).
The reference replay at bd02f6f1 confirmed both counts and the
[eight downstream files](modes.tsv) passed in all four modes.
Reference counts across the ten files sum to 17,407 definitions,
including repeated dependencies. Extraction/Properties still failed
at line 120 and is excluded.

## Control

The same reference command with `/usr/bin/time -lp` on
Definition/Typed/Properties/Definition/Primitive.agda returned the
same 669 definitions for all runs. Times include concurrent work.

| Revision | Wall s | User s | Peak RSS MB | Retired instructions G |
| --- | ---: | ---: | ---: | ---: |
| 91a511ce | 6.29 | 5.99 | 660.87 | 46.171 |
| 5d2de467 | 8.39 | 6.16 | 660.05 | 46.154 |
| 5d2de467 | 10.20 | 6.57 | 659.96 | 46.214 |
| 91a511ce | 8.83 | 6.53 | 660.75 | 46.159 |

Elapsed time rose on average. Retired instructions and peak memory
changed by less than 0.2%. No speedup is claimed.
