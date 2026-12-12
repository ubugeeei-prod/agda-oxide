# Checked macro operands

On Darwin arm64, run `agx check --include <root> <root>/Cubical/Displayed/Auto.agda`
against Cubical f92da774. Both development builds checked the same
81 definitions. After one warm-up pair, alternate fresh processes under
`/usr/bin/time -lp` over [nine pairs](checks.csv). Some checks of
Displayed.Record ran concurrently. It is excluded from the timing
comparison because only the new build accepts it.

| Median | b0cf0ca2 | [Macro operands](../../../decisions/0932_macro_operands.md) |
| --- | ---: | ---: |
| Wall seconds | 0.53 | 0.54 |
| User seconds | 0.51 | 0.51 |
| Peak RSS bytes | 86,573,056 | 86,425,600 |
| Retired instructions | 4,750,311,273 | 4,752,188,599 |

Wall time rose 10 ms, instructions rose 0.04% and peak RSS fell 144 KiB.
