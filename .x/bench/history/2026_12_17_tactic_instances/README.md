# Instance search before a reflected trial

Repeat the [ByEq control](../2026_12_17_nested_reflection/README.md)
using 257bf3d4f (A) and the [instance change](../../../decisions/2408_reflected_instances.md)
(B). The output was identical for all eight runs, with 23 definitions.
The second batch reversed the order and overlapped a corpus run.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.41 | 3.25 | 337870848 | 39006177901 |
| B | 3.58 | 3.43 | 338231296 | 38996461534 |
| B | 3.56 | 3.40 | 338952192 | 38994456758 |
| A | 3.27 | 3.20 | 338264064 | 38966370146 |
| B | 3.38 | 3.30 | 337936384 | 38955695639 |
| A | 3.25 | 3.18 | 337870848 | 38954990855 |
| A | 3.22 | 3.15 | 337870848 | 38941432511 |
| B | 3.22 | 3.14 | 337887232 | 38941705817 |

Mean user time increased from 3.195 to 3.3175 seconds (+3.8%).
Peak RSS increased by 672 KiB at the high end. Retired instructions
varied by less than 0.2% across all eight runs. The second batch
showed a smaller time difference.
