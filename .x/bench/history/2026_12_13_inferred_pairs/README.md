# Inverting a pair in Displayed.Function

Use lines 1–123 of Cubical f92da774 `Cubical/Displayed/Function.agda`
and rename the module to `ObserveDisplayed`. The suffix has different
verdicts. This prefix includes the first applied dependent function
equivalences. Both development builds on Darwin arm64 checked exactly
70 definitions with `agx check --include <root> <root>/ObserveDisplayed.agda`.
Run each build in a new process under `/usr/bin/time -lp` and alternate
the order over nine [pairs](checks.csv) after a warm-up pair.

| Median | 3daf6382 | [Pair inference](../../../decisions/0919_inferred_pairs.md) |
| --- | ---: | ---: |
| Wall seconds | 0.53 | 0.52 |
| User seconds | 0.50 | 0.50 |
| Peak RSS bytes | 85,803,008 | 85,753,856 |
| Retired instructions | 4,711,806,610 | 4,711,786,960 |

Wall time moved one timer tick. No speedup is inferred.
