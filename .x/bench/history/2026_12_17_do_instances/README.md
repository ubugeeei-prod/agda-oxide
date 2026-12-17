# Instance resolution for do continuations

Compare the release checker at 44fb5bbab (A) with the
[continuation change](../../../decisions/2407_do_instances.md) (B).
Use the [six agda-prelude inputs](../2026_12_17_reflected_levels/checks.txt)
together with one job, compact diagnostics and the manifest include
directory. The four processes produced identical output.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.58 | 0.51 | 63782912 | 5939770203 |
| B | 0.63 | 0.54 | 63946752 | 5905667532 |
| B | 0.78 | 0.72 | 64438272 | 5907908414 |
| A | 0.77 | 0.72 | 64012288 | 5890428261 |

Mean user time rose from 0.615 s to 0.630 s. The two B instruction
counts fall within the range of A. The highest B peak RSS is 416 KiB
above the highest A sample.
