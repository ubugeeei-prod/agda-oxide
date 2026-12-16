# Expose nested function carriers at written levels

[Decision 2225](../../../decisions/2225_nested_quantifier_indices.md) · [Samples](samples.tsv)

Compare `20b907cb` against the nested quantifier change on `e9c48739` on Apple arm64 with OxCaml 5.4.0+ox.
Each pass checks 6 original Cubical Mini files with 375 definitions.
Use one fresh process per file under `/usr/bin/time -lp` with
`check --jobs 1 --diagnostics compact --eval-mode reference` and
the package source root as include directory. Sum the times and retired
instructions and take the maximum RSS per pass.

| Pass | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| before1 | 5.25 | 2.50 | 73646080 | 20183777325 |
| after1 | 4.64 | 2.48 | 73580544 | 20154814640 |
| after2 | 4.46 | 2.49 | 73629696 | 20155737081 |
| before2 | 3.03 | 2.46 | 73531392 | 20155329094 |

Observed 0.071% fewer instructions and 16 KiB lower peak RSS.
Concurrent work affects elapsed time. No speed claim.

Agda 2.8.0 in ordinary mode and the four Ag2O modes agree on two valid
examples, an index of the wrong type and an unsolved hole. The optional
Agda --double-check run rejects both positive reductions with
InstanceNoCandidate, including the simpler case already accepted by
the previous build. These are ordinary package checks.

The generalization, instances, metas, elab, expression and declarations
suites passed, including the duplicate and level-zero witness controls.
The original Sigma/Properties checks 114 definitions. Pi/Properties
still stops at a later application.
