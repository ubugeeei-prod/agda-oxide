# Mixed instance queues in reflected trials

Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job on Darwin arm64. A is the release
checker from d76e487a5 and B includes the [prefix pass](../../../decisions/2411_mixed_tactic_instances.md).
Output for 23 definitions matched in every run.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.46 | 3.31 | 338116608 | 38982536002 |
| B | 3.48 | 3.37 | 338132992 | 38972137559 |
| B | 3.62 | 3.45 | 338640896 | 39025887313 |
| A | 3.47 | 3.38 | 338624512 | 38935726824 |
| B | 4.00 | 3.81 | 338378752 | 38998198792 |
| A | 4.13 | 3.94 | 339116032 | 38996117152 |
| A | 3.41 | 3.32 | 338149376 | 38945552406 |
| B | 3.39 | 3.30 | 338329600 | 38933310345 |

B averaged 1.9% more user time in the first batch. The second
batch reversed the order and had slower initial runs for both builds.
Across both batches mean user time was 3.4875 s on A and 3.4825 s
on B. The run-to-run variation exceeds that difference.
