# Inline translation of macro results

[Two ABBA rounds](controls.tsv) compared release code from `9adc1d71a`
(A) with the ordinary constructor check (B). Fresh reference processes
checked the 222 definitions of Cubical Mini `Meta/Record.agda` with
one job, default budgets and [prepared imports](../2026_12_19_cubical_mini_discreteness/README.md).
Mean user CPU rose from 2.685 to 2.698 seconds and peak RSS fell from
162,611,200 to 162,349,056 bytes under concurrent package checks.
The [macro regression](../../../decisions/2686_inline_macro_results.md)
exercises the previously unsupported case separately.
