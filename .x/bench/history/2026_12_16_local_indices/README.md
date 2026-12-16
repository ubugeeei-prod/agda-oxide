# Retrying local splits at literal indices

[Decision 2295](../../../decisions/2295_local_indices.md) allows instance
resolution after checking the enclosing use of a stalled local definition.
[Raw samples](runs.tsv) compare the pinned release build at 66d07f0d5
(ir0) with the retry (ir1). Launch one fresh process per row under
`/usr/bin/time -lp` on the shared M5 Pro in ABBA BAAB order for each
input. Use `check --jobs 1 --diagnostics compact --include . --include CUBICAL`
with the default evaluator and limits.

| Input | Definitions | Mean wall | Mean user CPU | Mean peak RSS | Mean instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Zed | 7 | +8.21% | +7.04% | +0.21% | +0.020% |
| Prefix | 4 | −6.23% | −5.87% | +0.09% | +0.005% |

All 16 processes succeeded with byte-identical reports per input. Zed
uses the explicit zero version of the first local lemma described in
[2289](../../../decisions/2289_composition_carrier.md), with module name
Zed. Prefix is the [earlier Group.Base control](../2026_12_16_successor_fields/README.md).
These include the imports. Zed was slower on this shared host, with a
small increase in retired instructions. Times varied in both directions.
The original literal was rejected by ir0 and is excluded from these
equal-result comparisons.
