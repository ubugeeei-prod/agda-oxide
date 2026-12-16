# Preserve instance premise values during matching

[Decision 2222](../../../decisions/2222_instance_premise_values.md) · [Samples](samples.tsv)

Compare `3ce3a7a5` against the premise change on `ef745d47` (only documentation and snapshots differ between bases) on Apple arm64 with OxCaml 5.4.0+ox.
Each pass checks 6 original Cubical Mini files with 375 definitions.
Use one fresh process per file under `/usr/bin/time -lp` with
`check --jobs 1 --diagnostics compact --eval-mode reference` and
the package source root as include directory. Sum the times and retired
instructions and take the maximum RSS per pass.

| Pass | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| before1 | 8.48 | 2.40 | 73662464 | 20205275751 |
| after1 | 5.93 | 2.39 | 73449472 | 20168176135 |
| after2 | 5.54 | 2.39 | 73531392 | 20169355242 |
| before2 | 6.16 | 2.46 | 73564160 | 20191599352 |

Observed 0.147% fewer instructions and 128 KiB lower peak RSS.
Concurrent work affects elapsed time. No speed claim.

Agda 2.8.0 with double checking and all four Ag2O modes accept a
unique matching premise and reject a different witness and ambiguous
premises. The ambiguity now reports both candidates. All 117 native
instance cases pass.
