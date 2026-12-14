# Predicate universe inference in agda-unimath

[Decision 1430](../../../decisions/1430_codomain_levels.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,275](../2026_12_15_reflected_clauses/current.txt)
plus 3 newly verified paths bring the total to **3,278 of 9,424** (34.78%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,225 for v0.9, 3,228 for 2d159b4d and 3,276 for f92da774.

agda-unimath reaches **1,913 of 3,071**. At ddf03a2c (the isolated
change integrated as b12c5c49), initial segments, connected set bundles
and their category checked 14, 23 and 1 definitions respectively.
Agda 2.8.0 accepted the same source bytes. All twelve individual Ag2O
invocations succeeded, with identical output across modes per module.
Run once per file. Combining all three exhausted the shared step budget
on the third input.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/agda_unimath/src "$FILE"
```

## Control

The same command in reference mode on foundation/equivalence-classes.lagda.md
checked 81 definitions with identical output. Pinned OxCaml, /usr/bin/time -lp,
concurrent load. Mean instructions fell 0.03% and peak RSS increased.
There is insufficient evidence for a speedup.

| Build | User s | Elapsed s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| ef685521 | 6.20 | 8.85 | 683376640 | 46897201469 |
| ddf03a2c | 5.83 | 6.41 | 685850624 | 46830829220 |
| ddf03a2c | 5.94 | 6.50 | 683278336 | 46821815985 |
| ef685521 | 6.03 | 6.50 | 682082304 | 46784137809 |
