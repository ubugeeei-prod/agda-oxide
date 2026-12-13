# Unary constructor transport on Cubical

Use [upstream Cubical](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its own library file. In the [earlier full report](../2026_12_13_package_coverage_81e9a119/upstream/cubical.json)
select the 407 failures whose first diagnostic was outside
Algebra.AbGroup.Base line 128. Recheck each with `f61b41cb`, using the
package root as the include directory and a 35-second limit. Of these,
37 passed, 362 were rejected and eight exhausted resources. Together
with the original 323, the 360 successes also passed in one batch.

34 failures reported Structures.Maybe at 108:36. The
[constructor rule](../../../decisions/1009_unary_transport.md) clears
that error in all 34. [Fresh processes](targets.tsv) give the path and
exit status. Structures.Maybe and Structures.Macro pass. 29 reach
Structures.Auto at 43:26 and three reach Structures.Relational.Maybe
at 99:13. The [combined list](checked.txt) contains the 360 earlier
successes plus the two gains. These checks are separate from v0.9.

## Equal-output control

Use pinned OxCaml development builds on Darwin arm64. Check both
`Cubical/Structures/Function.agda` and `Cubical/Data/Prod/Properties.agda`
in one fresh process with `agx check --diagnostics compact --include ROOT`
and the default evaluator. Alternate order and drop the warmup pair.
Each pair produced identical stdout with seven and 53 definitions.
Other checks ran concurrently. [Eight pairs](pairs.csv) measured with
`/usr/bin/time -lp` gave these medians.

| Build | Wall ms | User ms | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| f61b41cb | 445 | 640 | 121,249,792 |
| Candidate | 435 | 630 | 122,642,432 |

Wall time fell by one timer tick while median RSS grew 1.1%.
The samples overlap. This is a correctness change.
