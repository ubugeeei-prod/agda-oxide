# Check projected arguments in paired function clauses

Release A at `34c1391c2` and B with the
[paired function change](../../../decisions/3519_paired_function_clauses.md)
used one job, default limits, compact diagnostics and
`OCAMLRUNPARAM=o=25`. For HoTT-Intro's `book.26-id-pushout`,
a 2,910,000 KiB external guard stopped A in reference mode at
3,261,497,344 bytes peak RSS. This is an incomplete run. B
[finished in all modes](integration.tsv) with 35 definitions,
using at most 2,343,665,664 bytes. Agda 2.8.0 accepted the pinned
module with its library flags.

The [alternating controls](controls.tsv) used fresh A B B A
processes in reference mode with the same settings. The pinned
files used their manifest includes. The final three cases check
the two lambda bodies in the regression, including a recursive
call on the original argument in each position. Both builds and
Agda 2.8.0 with double checking agree on acceptance and both
rejections. The compact results matched within each group.
The changed release passed 2,529 named cases and 30 module
system comparisons.

Descent used 0.19% more user CPU and about 4 MB more peak RSS.
Bases and Descent each retired under 0.05% more instructions.
The last three user timings were below timer resolution.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.740 | 1.730 | -0.16% | -229,376 |
| Function-universe | 3.120 | 3.105 | -0.05% | -786,432 |
| Bases | 2.780 | 2.770 | +0.03% | +98,304 |
| Descent | 21.010 | 21.050 | +0.04% | +4,177,920 |
| Paired recursion | 0.000 | 0.000 | +0.01% | +16,384 |
| Left cycle | 0.000 | 0.000 | -0.11% | +16,384 |
| Right cycle | 0.000 | 0.000 | -0.24% | 0 |
