# Retain completed arguments under repeated projections

Compare the release at `3499d90a5` (A) and `214231d6c` with the
[pruning change](../../../decisions/3515_repeated_projection_arguments.md)
(B) in A B B A order. The intervening commits added only measurements,
inventory entries and a rename test. The
[reference runs](controls.tsv) used compact output, one job, the
manifest roots, default limits and `OCAMLRUNPARAM=o=25`. All
results agreed within each group. The [four evaluators](integration.tsv)
also checked the 322 definitions in chapter 18 on the changed release.
The native checks passed 2,527 named cases and 30 module system
comparisons.

The circle used 69.4% less user CPU and 51.0% less peak RSS.
For Function-universe the instruction count increased by less than
0.001%. Bases used another 112 KiB of peak RSS.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.760 | 1.740 | -0.19% | -180,224 |
| Function-universe | 3.135 | 3.120 | +0.00% | -278,528 |
| Bases | 2.815 | 2.795 | -0.03% | +114,688 |
| Circle | 57.960 | 17.750 | -73.60% | -1,325,727,744 |
