# Local type families in finite sequences

[Decision 1447](../../../decisions/1447_local_families.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,330](../2026_12_15_full_reduction/current.txt)
plus 1 newly verified path brings the total to **3,331 of 9,424** (35.35%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,278 for v0.9, 3,281 for 2d159b4d and 3,329 for f92da774.

agda-unimath now has **1,914 of 3,071** files. On 6c245808 the local
family application failed at lists/finite-sequences-of-types.lagda.md:99:57.
The isolated change 349111e6 (integrated as a475f515) checked 13 definitions
in all four modes with identical output. Agda 2.8.0 accepted the same
file in a clean copy of the library with `--no-default-libraries`.

```sh
f=.x/fixtures/git/agda_unimath/src
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$f" "$f/lists/finite-sequences-of-types.lagda.md"
```

## Same-output controls

Use the command above in reference mode on
lists/insert-at-index-finite-sequences.lagda.md (5 definitions). Also
use `--include .x/fixtures/git/graded_type_theory --include .x/fixtures/git/standard_library/src`
in place of the agda-unimath include
on Graded/Modality/Morphism/Type-configuration.agda (1,155 definitions).
All builds used the pinned compiler. The table gives user seconds,
peak RSS bytes and retired instructions from /usr/bin/time -lp in
baseline, change, change, baseline order.

| File | Build | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: |
| Insert | 6c245808 | 8.06 | 650264576 | 56940506991 |
| Insert | 349111e6 | 8.65 | 650133504 | 56910253495 |
| Insert | 349111e6 | 8.14 | 650477568 | 56994234161 |
| Insert | 6c245808 | 8.19 | 650756096 | 56913606963 |
| Configuration | 6c245808 | 8.56 | 773160960 | 59205052232 |
| Configuration | a0c97451 | 9.22 | 772866048 | 59155808035 |
| Configuration | a0c97451 | 8.60 | 771522560 | 59145242644 |
| Configuration | 6c245808 | 8.01 | 774094848 | 59200741765 |

a0c97451 was integrated as 49176fdf. Mean instructions changed by
+0.04% and −0.09% respectively. Mean user time rose 3.3% and 7.5%
under concurrent load. Neither change claims a speedup.
