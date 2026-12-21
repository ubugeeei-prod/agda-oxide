# Reuse independent erasure checks under sibling binders

Release A (6778bec1d) and B (the [change](../../../decisions/3310_sibling_erasure_checks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9325 and 0.9325 seconds
of user CPU. Maximum resident sizes were 202801152 and 202702848
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7900
and 1.7775 seconds with peak resident sizes of 272121856 and 272580608 bytes.

The [sibling case](siblings.tsv) used the arrow example from
`metas_erasure_test.ml` at depth 17 with Base in the final branch and
both erasure and without-K enabled. All eight outputs agreed on seven
definitions. Mean retired instructions fell from 1,034,339,837 to
156,382,109 and peak RSS from 25,362,432 to 23,248,896 bytes. User
time for B rounded to zero at the timer's resolution.

A four-entry bucket trial increased Function-universe instructions
by 1.8% and peak memory by 4.9 MiB on an earlier baseline. Keeping
the original direct lookup limited the increase here to 0.31% and
448 KiB. Substitution used 96 KiB less at peak.
