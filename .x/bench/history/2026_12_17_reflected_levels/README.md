# Reflected function sorts

Run the [six agda-prelude inputs](checks.txt) together in a release
process with one job, compact diagnostics and the manifest include
directory. A uses the checker at 97a77558c. B adds the
[reflected sort change](../../../decisions/2405_reflected_levels.md).
All outputs were byte-identical.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.53 | 0.50 | 63766528 | 5888827347 |
| B | 1.33 | 0.48 | 63963136 | 5885599777 |
| B | 0.51 | 0.48 | 63930368 | 5852774907 |
| A | 0.51 | 0.48 | 63799296 | 5853363066 |

One B run took 1.33 s during a build. The user times were within
0.02 s across all runs. Peak RSS increased by at most 192 KiB.
