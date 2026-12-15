# Checked clauses in reflected definitions

[Decision 1462](../../../decisions/1462_quoted_patterns.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,356](../2026_12_15_absurd_indices/current.txt)
plus 1 newly verified path brings the total to **3,357 of 9,424** (35.62%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,304 for v0.9, 3,307 for 2d159b4d and 3,355 for f92da774.

agda-unimath reaches **1,927 checked files**. Agda 2.8.0
accepted the original source. At bd02f6f1 all four modes reported
23 definitions with identical standard output and no diagnostics.
Run from the repository root for reference, cached, native and projection.

```sh
src=.x/fixtures/git/agda_unimath/src
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$src" "$src/reflection/definitions.lagda.md"
```

Agda and all four evaluators accepted a direct quotation and rejected
mutations of the binder, variable, body and absurd index. The quotation
and meta suites passed 19 and 104 cases respectively.

## Cost

The same reference command for `reflection/terms.lagda.md` gave
30 definitions in every run under the pinned OxCaml toolchain.
The isolated change is 685cbe6e on 91a511ce.

| Revision | Elapsed s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| 91a511ce | 0.27 | 56213504 | 2308645645 |
| 685cbe6e | 0.26 | 56147968 | 2290921128 |
| 685cbe6e | 0.40 | 56197120 | 2307068341 |
| 91a511ce | 0.26 | 56016896 | 2294813668 |

The slowest run used the change. No speedup is claimed.
