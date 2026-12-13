# Postfix operators between record fields

The [record rule](../../../decisions/1076_record_operators.md) moves
Cubical.Categories.Adjoint past its previous rejection at line 193.
Core, elaboration and the owned feature tests pass.

## Cubical upstream f92da774

The [cumulative list](checked.txt) contains 622 distinct paths. Agda
2.8.0 accepted Checked406 with all 622 imports in that order, SHA-256
`bab1b997a57eedf206d8c8da01cc45375c2922d19b82f1a47e2f221616f6be4b`.
Use [ordinary importer mode](../2026_12_13_reflected_set/README.md).
The agx count is a lower bound accumulated across builds.

The [individual checks](results.tsv) use one reference process per
path with one job, compact diagnostics, default limits and the
checkout as include root. Exit 1 means rejection and exit 3 means the
step budget ran out. The diagnostic location can be in an import.

| Build | Selection | Checked | Rejected | Incomplete |
| --- | --- | ---: | ---: | ---: |
| e39905f4 | 77 category candidates | 46 | 31 | 0 |
| e39905f4 | 40 other candidates | 0 | 35 | 5 |
| 282ab98b | 23 checks importing or defining Adjoint | 18 | 5 | 0 |

Of the first 46, the [previous list](../2026_12_13_dependent_pairs/README.md)
already includes 45. Add Displayed.Instances.Path and the 18 new
passes in the last row. Three remaining checks stop at Instances.Sets,
one at Instances.Functors.Currying and one at Limits.RightKan.
The last requires the unsupported `--lossy-unification` option.

At 282ab98b all 46 successes from the first row also passed
in one six-job reference invocation in table order. The module
names and definition counts matched, with empty stderr.

## Package replays at 282ab98b

The standard library passed in reference mode with three jobs,
split into 1,024 and 163 files. The success and warning streams
matched [the earlier run](../2026_12_13_truncated_types/projects.md#reproduction).
Reference, native, cached and projection modes all reproduced the
same 171 Cubical v0.9 and 103 agda2hs successes using two jobs.

### Additional projects

All [1,185 previous successes](../2026_12_13_level_sums/accepted.txt)
passed again. Group those paths by project in list order and run
one reference invocation per nonempty group with the arguments in
the [previous inventory](../2026_12_13_level_sums/projects.md).
Use five jobs for TypeTopology and agda-unimath and three for
the other groups. Compare the checked paths in order.

In addition, run agx check separately with the agda-unimath src
include root on `src/foundation/truncations.lagda.md`. It passed
with 93 definitions at the default limit, as in the
[comparison with Agda](../2026_12_13_non_cubical_conversion/README.md).
That brings agda-unimath to at least 520 of 3,071 (16.93%) and the
40-project inventory to at least 1,186 of 7,647 (15.51%). The
replays did not use the per-file timeout of the original survey.
The remaining 6,461 files were not reclassified in this measurement.

## Equal-output control

Repeat the [alternating reference control](../2026_12_13_level_sums/README.md)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight pairs](pairs.csv) after warmup had identical success
lines (52 and 4 definitions). Corpus checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e39905f4 | 2.185 | 1.125 | 130,834,432 | 7,615,642,783 |
| Parenthesized names | 2.345 | 1.145 | 130,875,392 | 7,615,217,098 |

Wall and user time rose by 7.3% and 1.8% respectively.
Instruction medians differed by less than 0.01%.
Keep the change for compatibility.
