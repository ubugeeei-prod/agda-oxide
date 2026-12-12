# Macro auxiliaries and backtracking

Run `agx check --include <root> <root>/Cubical/Reflection/RecordEquiv.agda`
on Cubical f92da774 with the Darwin arm64 development builds. Both
versions checked exactly 73 definitions. Run each in a fresh process
under `/usr/bin/time -lp`, alternating the order over nine [pairs](checks.csv)
after one warm-up pair. Native tests also ran on this host.

| Median | 68022460 | [Macro auxiliaries](../../../decisions/0922_macro_auxiliaries.md) |
| --- | ---: | ---: |
| Wall seconds | 0.51 | 0.50 |
| User seconds | 0.49 | 0.49 |
| Peak RSS bytes | 82,427,904 | 82,067,456 |
| Retired instructions | 4,574,610,473 | 4,571,713,233 |

The one-tick difference in wall time is within the observed spread.
Displayed.Auto has different verdicts and is excluded from the timing
comparison.
