# Cubical replay with deferred projection

All [652 paths](../2026_12_13_record_composition/checked.txt) passed with
[deferred projection](../../../decisions/1083_projection_demand.md)
and default work limits. The checkout matched the Git object IDs of
all 1,257 Agda files under Cubical at f92da774. The previous
[25-file importer](../2026_12_13_record_composition/README.md)
also passed again.

## Reproduction

Use a separate process per row with the reference evaluator, one job,
compact diagnostics and the checkout as the include root. For each
row create a module in the checkout named as shown. Put
`module NAME where` on the first line. Add one import per path in
the indicated one-based ranges of checked.txt, replacing slashes
with dots and removing the .agda suffix. For rows 171–186 check the
16 original files individually.

| Importer | Lines of checked.txt | Modules |
| --- | --- | ---: |
| Slice419gc | 55–166 | 112 |
| Slice419gz | 187–188, 541–543, 622–652 | 36 |
| Slice419gd | 189–337 | 149 |
| Slice419gf | 338–411 | 74 |
| Slice419gh | 412–540 | 129 |
| Slice419gr | 544–621 | 78 |
| Slice420ga | 1–20 | 20 |
| Slice420gb | 21–35 | 15 |
| Slice420gc | 36–50 | 15 |
| Slice421ga | 51–54, 167–170 | 8 |

Agda 2.8.0 with the [ordinary flags](../2026_12_13_reflected_set/README.md)
accepted all 652 imports together as Checked419 (SHA-256
`786a10673d989eff60e9e579aed0a900cf520cdd3e88d1b9b2d57303aa79dc52`).
At 7df1f301 agx exhausted its shared budget on that single importer.
A diagnostic run with `--max-steps 500000000` passed in 99.56 seconds.
Only the default-budget checks above count toward coverage.

## Regression

At 7df1f301 five individual Codata files exhausted the default
budget. They were Everything, M.M, M.M.Properties, M.itree and
M.stream. The following single-process measurements use
Codata.Everything on Apple Silicon macOS. Concurrent work varied.
The exhausted run records a failure and is excluded from timing
comparisons. The revised checker also retains all 96 definitions
in Categories.Instances.Sets.

| Build | Result | Wall (s) | User (s) | Peak RSS (bytes) |
| --- | --- | ---: | ---: | ---: |
| 0b63e249 | Pass | 28.98 | 28.74 | 369,131,520 |
| 7df1f301 | Exhausted | 40.76 | 40.35 | 395,558,912 |
| Deferred projection | Pass | 29.02 | 28.63 | 368,181,248 |

## Equal-output control

Run the [previous procedure](../2026_12_13_record_composition/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.S2.Base.
The [eight alternating pairs](pairs.csv) produced identical checks
(52 and 4 definitions). Median wall time rose 1.5%, user time 1.1%
and instructions 0.003%. Other corpus checks ran concurrently.

| Median | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 7df1f301 | 0.985 | 0.940 | 130,908,160 | 7,625,746,105 |
| Deferred projection | 1.000 | 0.950 | 130,891,776 | 7,625,988,493 |
