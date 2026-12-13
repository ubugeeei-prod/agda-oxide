# Colimits and Eilenberg–Mac Lane types

[702 previously checked files](../2026_12_13_colimits/README.md)
plus these four give at least 706 of 1,257 (56.17%) on Cubical
f92da774. Run each original source separately with default limits
and `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/HITs/PATH`.
Revision 4d024077 checks all four in reference mode.

| Path under Cubical/HITs | Local definitions |
| --- | ---: |
| [Colimit/Examples.agda](../../../decisions/1109_projected_field_splits.md) | 19 |
| Colimit.agda | 0 |
| [EilenbergMacLane1/Properties.agda](../../../decisions/1110_lifted_cube_fields.md) | 25 |
| EilenbergMacLane1.agda | 0 |

Both public modules re-export checked imports. The two implementation
files and Colimit also passed all four evaluators through 25aa8198.
Agda 2.8.0 accepted both import groups.

## Equal-output controls on Apple Silicon

Use the [finite induction procedure](../2026_12_13_finite_induction/README.md#controls-on-apple-silicon)
on 6990406f versus the two split changes, then versus 4d024077. All
builds checked the same 52 and four definitions. Each pair of rows
gives medians from eight alternating pairs after warmup under concurrent
load. These small differences do not establish a speedup.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 6990406f | 0.96 | 0.91 | 130,949,120 | 7,660,200,719.5 |
| [25aa8198](splits.csv) | 0.97 | 0.92 | 131,211,264 | 7,666,607,905.5 |
| 6990406f | 0.92 | 0.88 | 131,031,040 | 7,661,881,175 |
| [4d024077](combined.csv) | 0.92 | 0.875 | 131,219,456 | 7,665,708,768.5 |

Repeat a path from a record to itself with a natural-valued field
split on zero and successor 2,500 times. Six alternating pairs on
16305586 with and without the projected field change gave 5,003
definitions and median wall and user times of 0.10 and 0.09 s on both
builds. RSS went from 38,707,200 to 38,649,856 bytes.

For [hidden domains](../../../decisions/1111_hidden_pattern_domains.md),
repeat the two-hidden-argument Fin test with an explicit carrier 256
times. Compare 85314a57 plus the function index change with the same
build plus hidden splits. Both checked 516 definitions. Across
[eight pairs](hidden.csv) wall and user medians stayed at 0.03 and
0.02 s. RSS went from 22,175,744 to 22,151,168 bytes and instructions
from 271,172,325.5 to 271,643,175. Quiver.Reachability through line
273 checks 50 definitions. The full file still exhausts its budget.

## GroupPath

Rename the first 96 lines of Algebra/Group/GroupPath.agda and inline
the library options. A single pair on 16305586 with and without
[trial-local reads](../../../decisions/1112_lossy_lambda_reads.md)
checked the same 83 definitions. User time went from 6.61 to 6.56 s,
RSS from 829,358,080 to 828,719,104 bytes and instructions from
62,534,491,615 to 62,493,028,170.

Through line 99 the baseline exhausted the default limit. Revision
4d024077 checked all 84 definitions in 6.38 user seconds. On the full
file both builds exhausted the same limit at different stages.
Instructions rose from 102,295,568,184 to 209,927,069,687 and RSS
from 856,753,112 to 1,589,510,144 bytes. Prefixes and resource
failures contribute no coverage.

### Rejected readback sharing trials

On ffa68b53 share the recent readback table across all transport
lines in one conversion at a fixed solution count. The 84-definition
control above still passed. User time rose from 6.38 to 6.54 s, peak
RSS from 827,129,856 to 828,882,944 bytes and instructions from
68,497,710,654 to 68,534,947,120. The full file still exhausted the
budget after 210,756,678,755 instructions. Extending the scope to
nested quotation and occurrence checks also exhausted it after
214,500,240,819 instructions. Keep the original per-line lifetime.
