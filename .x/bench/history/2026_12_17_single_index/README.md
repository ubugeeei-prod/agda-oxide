# Inferring one equality index

Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job on Darwin arm64. A is the release
checker from c1d4ad5f3 and B includes the [single-index change](../../../decisions/2413_single_equality_index.md).
The four outputs for 23 definitions were identical.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.27 | 3.19 | 338542592 | 38919408690 |
| B | 3.23 | 3.16 | 337903616 | 38918375504 |
| B | 3.23 | 3.16 | 337920000 | 38918773231 |
| A | 3.40 | 3.31 | 338018304 | 38929561169 |

Mean user time was 3.25 s on A and 3.16 s on B. Retired
instructions varied by less than 0.03% across the four runs.
