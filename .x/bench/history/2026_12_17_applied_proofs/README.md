# Applying symmetry to a proof macro

Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job on Darwin arm64. A is the release
checker from 0d7cb2217 and B includes the [application change](../../../decisions/2412_applied_proof_macros.md).
All four runs reported identical output for 23 definitions.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.34 | 3.21 | 338132992 | 38945316403 |
| B | 3.26 | 3.19 | 338034688 | 38918357603 |
| B | 3.29 | 3.22 | 337969152 | 38916026241 |
| A | 4.46 | 4.30 | 338526208 | 38967837022 |

The next build overlapped the last A sample. The first three user
times differ by at most 30 ms. Retired instructions varied by less
than 0.14% over the four runs.
