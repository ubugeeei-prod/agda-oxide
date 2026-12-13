# Postfix operators between record fields

The [record rule](../../../decisions/1076_record_operators.md) moves
Cubical.Categories.Adjoint past its previous rejection at line 193.
Core, elaboration and the owned feature tests pass.

Repeat the [alternating reference control](../2026_12_13_level_sums/README.md)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight pairs](pairs.csv) after warmup had identical success
lines (52 and 4 definitions). Corpus checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e39905f4 | 2.185 | 1.125 | 130,834,432 | 7,615,642,783 |
| Parenthesized names | 2.345 | 1.145 | 130,875,392 | 7,615,217,098 |

Wall and user time rose by 7.3% and 1.8% respectively.
Instruction medians differed by less than 0.01%.
Keep the change for compatibility.
