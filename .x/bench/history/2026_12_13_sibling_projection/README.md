# Sibling projections in eta records

Run `agx check --include <root> <root>/Cubical/Reflection/RecordEquiv.agda`
on Cubical f92da774 with the Darwin arm64 development builds. Both
checked exactly 73 definitions. Use a fresh process per run with
`/usr/bin/time -lp` and alternate the order over nine [pairs](checks.csv)
after a warm-up pair. IterativeSets.Identity has different verdicts,
so it is excluded from this comparison.

| Median | f4f89f36 | [Sibling selection](../../../decisions/0920_sibling_projection.md) |
| --- | ---: | ---: |
| Wall seconds | 0.50 | 0.50 |
| User seconds | 0.48 | 0.48 |
| Peak RSS bytes | 82,313,216 | 82,362,368 |
| Retired instructions | 4,581,064,408 | 4,541,103,084 |

Wall time was unchanged. Median peak RSS increased by 48 KiB.
