# Explicit interval lambdas in reflected paths

The [path checks](../../../decisions/2731_reflected_path_lambdas.md) passed 137 metaprogram cases, both reflection
and level differential checks and the expression, quotation, metavariable
and elaboration suites.

[Alternating one-job reference checks](controls.tsv) agreed on all 61
definitions in Logic.Omniscience. A at a0ca3827c averaged 3.775 seconds
user CPU with peak RSS 172,949,504 bytes. B with this change averaged
3.7875 seconds, up 0.0125 seconds, with peak RSS 172,670,976 bytes.
Other checks ran concurrently.
