# Witness inference under a rigid function

Compare development builds at b75c3d41 and with the
[sibling field change](../../../decisions/0967_sibling_argument.md).
On Darwin arm64 with OxCaml 5.4.0+ox, copy the standard library v2.4
Data.Nat.InfinitelyOften module to Idx.agda, rename the module to Idx
and supply `{proj₁ w₂}` after `m≢1+m+n (proj₁ w₁)` on line 97.
This makes the witness explicit so that both versions finish all 36
definitions. The original file now checks too.

Time fresh processes with
`/usr/bin/time -lp agx check --include <src> --include <dir> <dir>/Idx.agda`.
Discard a warm-up pair and alternate the order across [seven pairs](checks.csv).
Both builds produced identical output throughout.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.35 | 0.35 |
| User seconds | 0.32 | 0.32 |
| Peak RSS bytes | 93,028,352 | 93,093,888 |
| Retired instructions | 2,993,347,271 | 2,994,098,810 |

Median peak RSS rose by 64 KiB and instructions by 0.025%. Wall and
CPU medians stayed within the same timer bins.
