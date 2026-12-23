# Settled meta prefix and indexed call graphs

Release builds of `89b2b0846` (A) and the
[change](../../../decisions/3715_settled_meta_prefix.md) (B) on a 32-vCPU
Blacksmith testbox (AMD EPYC). Hardware counters are not available there.

## Paired corpus

303 files drawn from the cumulative ledger, the standard library, Cubical and
agda-categories, stratified by project, with the manifest include roots and
`--jobs 1`. Twenty-eight files ran at once under a 20-second timeout. A timed
out file counts as 20 seconds, which understates a gain.

| | A | B |
| --- | ---: | ---: |
| Total CPU s | 1,532.63 | 1,422.18 (−7.21%) |
| Accepted within the timeout | 218 | 229 |

Exit status and output agreed on every file that finished under both builds.
The geometric mean ratio over the 252 files above 0.1 s was 0.961, with a 95%
interval of 0.942 to 0.980. The median file ratio was 0.990, so most small
files do not change.

One run per file at this load varies by up to 40%. The 40 files with the
largest apparent slowdown were measured again, seven alternating runs each
and six at a time. Their minima sum to 25.21 s under A and 25.34 s under B.
No slowdown was reproduced beyond that noise.

## Scaling

Generated modules with one recursive function per name, checked in one
process each.

| Calls | A s | B s |
| --- | ---: | ---: |
| Ring of 100 functions | 5.94 | 0.13 |
| 40 functions that all call each other | 0.21 | 0.02 |
