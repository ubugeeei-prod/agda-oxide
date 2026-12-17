# Termination through eta record indices

Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job on Darwin arm64. A is the release
checker from 3bc3b999f and B includes the [index change](../../../decisions/2410_eta_record_indices.md).
Each process printed the same output for 23 definitions.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.38 | 3.24 | 338018304 | 38968479741 |
| B | 3.21 | 3.15 | 338083840 | 38916623193 |
| B | 3.21 | 3.15 | 338100224 | 38915436043 |
| A | 3.26 | 3.18 | 337920000 | 38941473572 |

Mean user time was 3.21 s for A and 3.15 s for B. The largest
peak RSS rose by 81,920 bytes. Two samples per build give limited
evidence about timing.
