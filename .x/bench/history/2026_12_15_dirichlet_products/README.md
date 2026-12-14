# Dirichlet products in subuniverses

## Additional projects

The [previous 3,083 files](../2026_12_15_branch_fields/current.txt)
and [three additions](additions.txt) give [3,086 distinct files](current.txt)
out of 9,424 across 47 projects (32.75%). The agda-unimath inventory
now includes 1,900 of 3,071 files. All three additions are independent
of Cubical. The separate counts are 3,033 with v0.9, 3,036 with
2d159b4d and 3,084 with f92da774.

These files already passed at `32a613bd`. The [four modes](modes.tsv)
checked 40, 26 and 20 definitions respectively at default limits, with
no diagnostics. For each path and mode run the following command.

```sh
/usr/bin/time -lp ag2o check --eval-mode "$MODE" --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agda_unimath/src "$FILE"
```

CLI SHA-256 on Apple Silicon
`6d194978d14ea7c5f8005c54c4e4219e998cfe855da667bff3a37f3633279d8d`.
Package runs overlapped. The timings include startup.

## Upstream check

Agda 2.8.0 accepted all three modules using the
[previous double-check procedure](../2026_12_14_map_domains/README.md#reproduce-the-source-checks).
The copy had 310 original sources. Six were checked afresh, including
the three additions. The others had matching cached interfaces.
Use this driver in `src/cluster.agda`.

```agda
{-# OPTIONS --guardedness #-}
module cluster where
import species.dirichlet-exponentials-species-of-types-in-subuniverses
import species.products-dirichlet-series-species-of-types-in-subuniverses
```
