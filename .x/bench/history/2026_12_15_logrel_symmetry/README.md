# Symmetry of conversion

[Decision 1442](../../../decisions/1442_logrel_symmetry.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,322](../2026_12_15_internal_tests/current.txt)
plus 1 newly verified path brings the total to **3,323 of 9,424** (35.26%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,270 for v0.9, 3,273 for 2d159b4d and 3,321 for f92da774.

LogRel-MLTT advances from [85](../2026_12_14_polarity_saturation/README.md)
to **86 of 94**. Agda 2.8.0 checked the unmodified Logrel-MLTT.agda
and README.agda with --no-default-libraries and --library-file
pointing to a list containing only the pinned standard-library.agda-lib.
The first root imports Definition.Conversion.Symmetry transitively.

Run each root separately with the default limits.

```sh
g=.x/fixtures/git
ag2o check --jobs 1 --diagnostics compact --eval-mode "$mode" \
  --include "$g/logrel_mltt" --include "$g/standard_library/src" \
  "$g/logrel_mltt/Definition/Conversion/Symmetry.agda"
```

Both af08a6af and the integrated a5b7685d checked 141 definitions
with byte-identical output and empty stderr across all four modes
within each build. Ten reduced cases matched Agda 2.8.0 with
--double-check --no-libraries, four accepted and six rejected.
The 243 unification and 40 definition cases passed on the integrated build.

| af08a6af | Elapsed s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 58.22 | 44.89 | 1641103360 |
| cached | 40.35 | 40.03 | 1635336192 |
| native | 41.00 | 40.62 | 1630240768 |
| projection | 41.02 | 40.65 | 1633796096 |

## Equal-output control

Use the same command with the absolute fixture directory and
Definition/LogicalRelation/Substitution/Introductions/Fst.agda
in reference mode under /usr/bin/time -lp, pinned OxCaml.
All four runs checked 76 definitions with identical output.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| acaa5f39 | 9.30 | 3.93 | 379781120 | 26563721005 |
| af08a6af | 10.29 | 3.76 | 381288448 | 26280565100 |
| af08a6af | 9.53 | 3.91 | 381796352 | 26294290888 |
| acaa5f39 | 9.81 | 3.68 | 379682816 | 26495185186 |

Mean instructions fell 0.91%, peak RSS rose 0.48% and user time
rose 0.79%. Elapsed time rose 3.72% on a busy host.
