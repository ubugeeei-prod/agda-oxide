# Dependent families in classical finite types

[Decision 1451](../../../decisions/1451_paired_projections.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,337](../2026_12_15_reflection_roles/current.txt)
plus 3 newly verified paths bring the total to **3,340 of 9,424** (35.44%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,287 for v0.9, 3,290 for 2d159b4d and 3,338 for f92da774.

agda-unimath reaches **1,923 of 3,071**. The isolated change a049a7fa,
integrated as 41894e81 with test formatting, checked classical finite
types (24 definitions), countable choice (26) and the algebraic theory
of groups (52). Each file gave identical stdout across four modes.
Run each path separately at the default limits.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/agda_unimath/src "$FILE"
```

Agda 2.8.0 accepted byte-identical sources with the package flags and
`--no-default-libraries`. The reduced tests used --no-libraries --double-check.
These are newly verified paths. They need not all have failed before
the change.

## Control

On lists/finite-sequences-of-types.lagda.md, reference mode checked
13 definitions with identical output in all four timed runs using
/usr/bin/time -lp and pinned OxCaml. Concurrent workload. Mean user
time rose 0.71% with a small reduction in retired instructions.

| Build | User s | Elapsed s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 349111e6 | 7.83 | 8.75 | 662831104 | 57319590075 |
| a049a7fa | 7.88 | 8.79 | 663289856 | 57312440273 |
| a049a7fa | 7.69 | 10.12 | 662732800 | 57319923975 |
| 349111e6 | 7.63 | 10.96 | 662798336 | 57369908337 |
