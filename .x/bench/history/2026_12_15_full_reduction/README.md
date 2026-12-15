# Full reduction in LogRel-MLTT

[Decision 1444](../../../decisions/1444_shared_termination.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,329](../2026_12_15_heap_splits/current.txt)
plus 1 newly verified path brings the total to **3,330 of 9,424** (35.34%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,277 for v0.9, 3,280 for 2d159b4d and 3,328 for f92da774.

LogRel-MLTT reaches **88 of 94**. Follow the [original source and
oracle procedure](../2026_12_15_logrel_symmetry/README.md), substituting
Definition/Conversion/FullReduction.agda. Agda 2.8.0 accepted it under
the umbrella entry point. At f6ad7249 and again on the integrated
f5e04b16, the four modes independently reported 175 definitions,
identical output and no diagnostics. On the integrated build,
105 expression tests, 62 termination tests and a differential test
passed. The isolated change matched Agda in 13 reduced cases across
all modes, four accepted and nine rejected.

At acaa5f39, an external memory guard sampled at roughly 100 ms
intervals stopped the reference run after 37.18 elapsed seconds
and 33.72 user seconds with peak RSS of 1,601,093,632 bytes.
That run has no completed timing. With the change, all modes
stayed below the 1,850,000 KiB guard and used default checker limits.

| f6ad7249 | Elapsed s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 26.13 | 25.96 | 696385536 |
| cached | 26.02 | 25.85 | 696713216 |
| native | 26.14 | 25.97 | 699514880 |
| projection | 26.10 | 25.95 | 706330624 |

Application/NegativeAxioms/Canonicity.agda hit the default step
budget after 48.00 elapsed seconds and 47.59 user seconds at
2,534,113,280 bytes peak RSS. It is excluded.

## Stable control

Repeat the linked Fst.agda control in reference mode with pinned
OxCaml. All four outputs matched at 76 definitions.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| af08a6af | 3.83 | 3.57 | 381566976 | 26300837980 |
| f6ad7249 | 3.50 | 3.39 | 384253952 | 26237455122 |
| f6ad7249 | 3.30 | 3.18 | 384991232 | 26195128808 |
| af08a6af | 3.48 | 3.37 | 380911616 | 26207029023 |

Mean instructions fell 0.14%, elapsed time fell 6.98% and peak
RSS rose 0.89%. Two observations per build give limited timing evidence.
