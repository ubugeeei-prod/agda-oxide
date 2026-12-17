# Nested pattern lambdas in reflected clauses

Repeat the [ByEq check](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job using fresh release processes.
A uses 5943eab95. B adds [nested scope handling](../../../decisions/2406_nested_reflection.md).
All four outputs matched byte for byte, with 23 definitions.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.28 | 3.17 | 338067456 | 38956683743 |
| B | 3.21 | 3.14 | 338100224 | 38938444795 |
| B | 3.17 | 3.11 | 338132992 | 38935696305 |
| A | 3.18 | 3.12 | 338083840 | 38936096260 |

Peak RSS was 16–64 KiB higher on B. The instruction counts varied by
less than 0.1% across all samples. The control uses a top-level pattern
lambda. The new nested path was exercised separately in X86.Common.
